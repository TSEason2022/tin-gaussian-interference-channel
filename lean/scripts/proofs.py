"""Independent module coverage, replay, and proof dependency cross-checks."""
import json
import re
from pathlib import Path

SIX = Path(".lake/packages/Six/formal")
ROOTS = {"TIN":Path("."), "Letters":SIX/"lean", "Six":SIX/"six/lean"}
CITED = "Six.sum_capacity_at_every_power"

def require(ok, message):
    if not ok:
        raise ValueError(message)

def closure(roots=("TIN",)):
    # The pinned projects use plain imports. Compare against binary imports in Replay.lean.
    todo, found = list(roots), set()
    while todo:
        mod = todo.pop()
        if mod in found:
            continue
        found.add(mod)
        path = ROOTS[mod.split(".")[0]] / (mod.replace(".", "/") + ".lean")
        txt = path.read_text()
        for name in re.findall(r"^(?:public |meta )*import\s+([.\w]+)", txt, re.M):
            if name.split(".")[0] in ROOTS:
                todo.append(name)
    return found

def replay_result(log, expected):
    lines = log.strip().splitlines()
    require(lines[-1].startswith("REPLAY_OK "), "No kernel acceptance record")
    require(not re.search(r'(?:panic|^error:|REPLAY_FAILED|REPLAY_ERROR|^warning:)',log,re.I|re.M),
            "Kernel replay reported a failure or diagnostic")
    tally = lambda text: {k:int(v) for k,v in re.findall(r"(\w+)=(\d+)",text)}
    stats = tally(lines[-1])
    mods = {s.split()[1]:tally(s) for s in lines if s.startswith("REPLAY_MODULE ")}
    records=[s for s in lines if s.startswith("REPLAY_MODULE ")]
    require(len(records)==len(mods), "Duplicate replay module record")
    starts=[tally(s) for s in lines if s.startswith("REPLAY_BEGIN ")]
    require(len(starts)==1 and sum(s.startswith("REPLAY_OK ") for s in lines)==1,
            "Duplicate or missing replay boundaries")
    require(starts[0]=={k:v for k,v in stats.items() if k!="matched"},"Changed replay totals")
    require(set(mods)==set(expected) and len(mods)==stats["modules"],"Incomplete kernel coverage")
    require(stats["matched"]==stats["unique"]>0, "Replay count differs")
    for key in ("raw","unique","theorems","codegen","shared"):
        require(sum(d[key] for d in mods.values())==stats[key], "Bad replay total for "+key)
    require(stats["raw"]==stats["unique"]+stats["shared"]+stats["codegen"],
            "A replay entry is unaccounted for")
    require(sum(s.startswith("REPLAY_CODEGEN ") for s in lines)==stats["codegen"],
            "Missing code-generation record")
    require(sum(s.startswith("REPLAY_SHARED ") for s in lines)==stats["shared"],
            "Missing shared definition record")
    require(all(re.fullmatch(r"REPLAY_(?:ROOT|IMPORT|BASE|MODULE|CODEGEN|SHARED|BEGIN|TRAVERSAL|AXIOM|OK) .+",s)
                and not re.search(r"(?:error|warning):",s) for s in lines), "Unexpected kernel output")
    bases=[s for s in lines if s.startswith("REPLAY_BASE ")]
    require(len(bases)==1 and re.fullmatch(r"REPLAY_BASE modules=\d+ targets=0 trustLevel=0",bases[0]),
            "Missing clean base check")
    stats["module_counts"] = {p:sum(m.split('.')[0]==p for m in mods) for p in ROOTS}
    trees=[tally(s) for s in lines if s.startswith("REPLAY_TRAVERSAL ")]
    require(len(trees)==1 and trees[0]["roots"]==stats["unique"] and trees[0]["visited"]>=stats["unique"],
            "Missing raw axiom traversal")
    stats["visited_constants"]=trees[0]["visited"]
    stats["transitive_axioms"]=sorted(s.split()[1] for s in lines if s.startswith("REPLAY_AXIOM "))
    require(stats["transitive_axioms"]==["Classical.choice","Quot.sound","propext"],
            "Incorrect raw axiom inventory")
    return stats,mods

def trace_result(log, manifest, declarations):
    data = [json.loads(s) for s in log.splitlines()]
    graph = {v["name"]: v for v in data}
    require(len(graph)==len(data),"Duplicate names in dependency trace")
    require(all(d["module"] in manifest["modules"] and d["kind"]!="axiom" for d in data),
            "Unrecognized declaration")
    require(all(d["name"] in graph and graph[d["name"]]["module"]==d["module"]
                and graph[d["name"]]["kind"]=="theorem" for d in declarations),
            "Audit and trace disagree")
    for rec in data:
        for edge in rec["deps"]:
            if edge["module"].split(".")[0]=="TIN":
                require(graph[edge["name"]]["module"]==edge["module"],"Lost TIN reference")
    def walk(n):
        reached, frontier, todo = set(), set(), [n]
        while todo:
            k=todo.pop()
            if k in reached:
                continue
            reached.add(k)
            for d in graph[k]["deps"]:
                if d["module"].split(".")[0]=="TIN":
                    todo.append(d["name"])
                else:
                    frontier.add(d["name"])
        return reached,frontier
    named={d['name'] for d in declarations if 'line' in d}
    results={}
    for rec in manifest["targets"]:
        n=rec["name"]
        names,ext=walk(n)
        if rec['module']=='TIN.Wydaeghe' and n!='TIN.Wydaeghe.upper':
            require(CITED in ext, "Missing the cited proof for "+n)
        elif rec["module"] not in ("TIN.Users","TIN.BridgeDecoder","TIN.Wydaeghe"):
            require(not ext, "Unexpected reference to [10] for "+n)
        results[n]=dict(local_declarations=len(names),references_to_external_project=sorted(ext),
                        named_lemmas=sorted((names & named)-{n}))
    require(CITED in results["TIN.Wydaeghe.gap_limit"]["references_to_external_project"],
            "External expansion is unlinked")
    return results

def probes(manifest):
    return "import TIN\n"+"".join(
        "#check "+d["name"]+"\n#print axioms "+d["name"]+"\n" for d in manifest["targets"])

def inspect_result(log,manifest,decls):
    require(not re.search(r"(?m)^(?:.*(?:error:|warning:)|.*sorryAx)",log),"Failed statement probe")
    byname = {d["name"]:d for d in decls}
    output = {}
    for target in manifest["targets"]:
        n=target["name"]
        require(len(re.findall(r"^"+re.escape(n)+r"(?:\.\{[^}\n]+\})?(?=\s|:)",log,re.M))==1, "Missing #check for "+n)
        match=re.findall(r"'"+re.escape(n)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)
        require(len(match)==1, "Missing #print axioms for "+n)
        axs=sorted(a.strip() for a in match[0].split(',') if a.strip())
        d=byname[n]
        require(d['module']==target['module'] and d['public'] and d['line'] and
                sorted(d['axioms'])==axs,"Target mismatch for "+n)
        output[n]=dict(status='passed',owner=d['module'],line=d['line'],axioms=axs)
    return output
