#!/usr/bin/env python3
"""Replay the Lean and certificate checks with Python's standard library."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import argparse, hashlib, json, os, platform, re, subprocess, sys, time
from pathlib import Path

os.chdir(Path(__file__).resolve().parents[1])
sys.path.insert(0,str(Path.cwd()))
from scripts import proofs
OUT = Path("reports")
OUT.mkdir(exist_ok=True)
STD = {"propext","Classical.choice","Quot.sound"}
MODS = sorted(["TIN"] + ["TIN."+p.stem for p in Path("TIN").glob("*.lean")])
os.environ.setdefault("LEAN_NUM_THREADS","3")
os.environ["LEAN_ABORT_ON_PANIC"]="1"

def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def require(test,msg):
    if not test:
        raise RuntimeError(msg)

def save(path,data):
    path.write_text(json.dumps(data,ensure_ascii=False,sort_keys=True,indent=2)+"\n",encoding="utf-8")

def run(tag,cmd):
    shown=["python3" if s==sys.executable else s for s in cmd]
    print("  "+" ".join(shown),flush=True)
    start=time.monotonic()
    f=OUT/(tag+".log")
    child_env=os.environ.copy()
    if tag.startswith("leanchecker"):
        child_env["LEAN_NUM_THREADS"]="1"
    with f.open("w",encoding="utf-8") as log:
        p=subprocess.run(cmd,stdout=log,stderr=subprocess.STDOUT,encoding="utf-8",env=child_env)
    output=f.read_text(encoding="utf-8")
    if tag=="build":
        output=output.replace(str(Path.cwd()),".")
        f.write_text(output,encoding="utf-8")
    summary["steps"].append(dict(command=shown,returncode=p.returncode,log=f.name,
                                  seconds=round(time.monotonic()-start,2)))
    require(p.returncode==0,f"{tag} failed\n{output[-1250:]}")
    return output

def snapshot():
    paths=[Path(n) for n in ("lakefile.toml","lake-manifest.json","lean-toolchain",
                             "verification.json","TIN.lean","Audit.lean","Replay.lean","Trace.lean","check.sh")]
    for folder in ("TIN","scripts","reference","certificates"):
        paths+=sorted(p for p in Path(folder).iterdir() if p.is_file() and not p.name.startswith(".")
                      and p.name!="try.sh")
    return {p.as_posix():sha(p) for p in paths}

def check_sources():
    ver=json.loads(Path("verification.json").read_text())
    require(set(ver["allowed_axioms"])==STD and ver["schema_version"]==1,"Wrong audit policy")
    require(sorted(ver["modules"])==MODS,"Missing or extra module in manifest")
    require(not list(Path("TIN").glob("*/**/*.lean")),"Unlisted submodule")
    imports=[s.split()[1] for s in Path("TIN.lean").read_text().splitlines() if s.startswith("import ")]
    require(sorted(imports)==MODS[1:],"TIN.lean must import every module exactly once")
    for f in [Path("TIN.lean"),*Path("TIN").glob("*.lean")]:
        clean=re.sub(r"/-.*?-/|--[^\n]*","",f.read_text(),flags=re.S)
        bad=re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|extern|run_cmd|elab|macro|trustCompiler|ofReduceBool|ofReduceNat)\b",clean)
        require(not bad,f"Disallowed token in {f}: {bad}")
        for setting in re.findall(r"set_option\s+(\S+)",clean):
            require(setting in ("maxHeartbeats","maxRecDepth"),f"Unexpected option {setting}")
    # This distribution pins the exact manuscript inventory. Its three
    # restricted files are held separately by the authors.
    ref=Path("reference/SHA256SUMS")
    require(sha(ref)=="57bc0ba9834b3fb0cb6cc2e4f5937a8c902a7d3af03ac0505389c8ada3992c75",
            "Wrong reference inventory")
    require({p.name for p in ref.parent.iterdir() if not p.name.startswith(".")}=={ref.name},
            "Keep manuscript files outside this repository")
    entries=ref.read_text().splitlines()
    require(len(entries)==3 and len(set(entries))==3 and all(
        re.fullmatch(r"[a-f0-9]{64}  [a-zA-Z0-9.-]+",s) for s in entries),"Bad reference digest")
    summary.update(reference_mode="Manuscript fingerprints only",paper_files_verified=False,
                   reference_inventory_sha256=sha(ref))
    before=snapshot()
    require(before==json.loads(Path("source-lock.json").read_text()),"Files differ from source-lock.json")
    summary["source_lock_sha256"]=sha("source-lock.json")
    return ver,before

def pins():
    packages=json.loads(Path("lake-manifest.json").read_text())["packages"]
    out={}
    for p in packages:
        if p["name"]=="Letters":
            require(p["type"]=="path" and
                    Path(p["dir"]).resolve()==Path(".lake/packages/Six/formal/lean").resolve(),
                    "Unexpected Letters source directory")
            continue
        folder=Path(".lake/packages")/p["name"]
        git=["git","-C",str(folder)]
        rev=subprocess.check_output(git+["rev-parse","HEAD"],text=True).strip()
        require(rev==p["rev"],f"Revision mismatch in {folder}")
        changed=subprocess.check_output(git+["status","--porcelain","-uno"],text=True)
        require(not changed,f"Modified dependency in {folder}")
        out[p["name"]]=rev
    require(out["Six"]=="99a22b02118beac3b9d047be315c71d2b9b12c79","Incorrect [10] revision")
    require(out["mathlib"]=="fc4f59e577feb1a4956671bc04ac18aaaf8cd842","Incorrect mathlib revision")
    out["Letters"]=out["Six"]
    return out

def declarations(log,manifest):
    mods=[]; decls=[]; total=[]; shared=[]
    for line in log.splitlines():
        if line.startswith("TIN_MODULE "): mods.append(line.split()[1])
        elif line.startswith("TIN_SHARED "): shared.append(line.split()[1:])
        elif line.startswith("TIN_THEOREM "): decls.append(json.loads(line.split(" ",1)[1]))
        elif line.startswith("TIN_AUDITED "): total.append(int(line.split()[1]))
        elif line.strip(): raise RuntimeError(f"Unexpected audit output {line[:150]}")
    require(sorted(mods)==MODS and total==[len(decls)] and len(decls)>0,"Incomplete Lean audit")
    index={(d["module"],d["name"]):d for d in decls}
    require(len(index)==len(decls),"Duplicate declaration")
    for n,other,owner in shared:
        require((owner,n) in index and other in MODS, "Unresolved shared equation lemma")
    summary["identical_shared_equations"]=shared
    used=set()
    for d in decls:
        require(d["module"] in MODS and set(d["axioms"])<=STD,"Unexpected owner or axiom")
        used.update(d["axioms"])
    target=manifest["targets"]
    require(target and len({d["name"] for d in target})==len(target),"Bad target manifest")
    for x in target:
        actual=index.get((x["module"],x["name"]))
        require(actual and actual["public"] and actual["type"],"Cannot find theorem "+x["name"])
        actual["target"]=True
    # Count explicit public theorem and lemma commands rather than compiler-generated fields.
    for f in sorted(Path("TIN").glob("*.lean")):
        name="TIN."+f.stem
        for no,line in enumerate(f.read_text().splitlines(),1):
            m=re.match(r"^(?:@\[[^]]+\]\s*)?(?:protected\s+)?(?:theorem|lemma)\s+([^\s:{(]+)",line)
            if not m: continue
            candidates=[d for d in decls if d["module"]==name and d["public"]
                        and d["name"].endswith("."+m[1])]
            # A module may also prove e.g. Piece.pieces. Prefer the exact qualified name.
            exact = [d for d in candidates if d["name"] == name+"."+m[1]]
            if len(exact)==1:
                candidates = exact
            require(len(candidates)==1,f"Could not match {f}:{no} ({m[1]})")
            require("line" not in candidates[0],f"Already indexed {f}:{no} ({m[1]})")
            candidates[0]["line"]=no
    summary.update(modules=len(mods)-1,kernel_theorem_declarations=len(decls),
                   matched_named_theorems=sum("line" in d for d in decls),targets=len(target),
                   axioms=sorted(used))
    save(OUT/"declarations.json",sorted(decls,key=lambda d:(d["module"],d.get("line",10**9),d["name"])))
    return decls

def verify(args):
    manifest,before=check_sources()
    version=run("version",["lake","env","lean","--version"]).strip()
    require("version 4.36.0" in version,"Unexpected Lean version")
    summary["lean"]=version
    build=run("build",["lake","build","+TIN:olean"])
    # Lake 4.36 recommends the optional module syntax for legacy imports.
    # Record those recommendations. All other diagnostics are fatal.
    warns=[line for line in build.splitlines() if "warning:" in line]
    expected="which is designed for use with the module system; consider adding `module` to the start of this file"
    unexpected=[w for w in warns if not w.endswith(expected)]
    require(not unexpected and "error:" not in build,"Review build diagnostics "+str(unexpected[:3]))
    summary["legacy_import_recommendations"]=len(warns)
    summary["dependencies"]=pins()
    # Use disjoint logs and fresh Lean processes. Both checks must complete.
    with ThreadPoolExecutor(max_workers=1) as worker:
        replay_job=worker.submit(run,"kernel",["lake","env","lean","-j1","--run","Replay.lean","TIN"])
        decls=declarations(run("audit",["lake","env","lean","-j1","Audit.lean"]),manifest)
        trace=run("trace",["lake","env","lean","-j1","Trace.lean"])
        evidence=proofs.trace_result(trace,manifest,decls)
        save(OUT/"dependencies.json",evidence)
        summary["targets_using_cited_theorem"]=sorted(
            n for n,d in evidence.items() if proofs.CITED in d["references_to_external_project"])
        probe=proofs.probes(manifest)
        (OUT/"Inspect.lean").write_text(probe,encoding="utf-8")
        listed=run("targets",["lake","env","lean","-j1","reports/Inspect.lean"])
        checks=proofs.inspect_result(listed,manifest,decls)
        save(OUT/"target-audit.json",dict(status="passed",targets=checks,n_targets=len(checks),
              method="Check owner and theorem kind, record the #check output, compare #print axioms with the aggregate audit."))
        official=["TIN.Theorems","TIN.LemmaOne","TIN.GaussianBenchmark","TIN.PhysicalTwo",
             "TIN.TransitionAxes","TIN.GeneralPath","TIN.MatrixBoxes","TIN.Rectangles",
             "TIN.Wydaeghe","Six.HighTheorem"]
        # A fresh process for each root avoids reusing any memory-mapped
        # regions after LeanChecker has freed the preceding environment.
        records=[]
        for root in official:
            checked=run("leanchecker-"+root,["lake","env","leanchecker","--verbose",root])
            require(checked.splitlines()==["replaying "+root],
                    "Unexpected LeanChecker output for "+root)
            records.append(checked)
        (OUT/"leanchecker.log").write_text("".join(records),encoding="utf-8")
        summary["leanchecker_modules"]=official
        if not args.lean_only:
            res=json.loads(run("finite",[sys.executable,"-B","scripts/replay.py"]))
            require(res["status"]=="pass" and res["checks"]==10 and len(res["rejected_tampering"])==2,
                    "Incomplete certificate check")
            save(OUT/"finite.json",res)
            for name in ["paths","knots","pairs"]:
                run(name,[sys.executable,"-B","scripts/gen_"+name+".py","--check"])
            summary.update(finite_checks=res["checks"],regenerated_data_files=3)
        expected_modules=proofs.closure()
        require(sorted(n for n in expected_modules if n.split(".")[0]=="TIN")==MODS,"Import inventory mismatch")
        replay=replay_job.result()
        stats,modules=proofs.replay_result(replay,expected_modules)
        counts=Counter(d["module"] for d in decls)
        require(all(modules[m]["theorems"]==counts[m] for m in MODS), "Replay/audit theorem count mismatch")
        save(OUT/"kernel-modules.json",modules)
        summary["kernel_replay"]=stats
    require(before==snapshot(),"Inputs changed during verification")
    require(pins()==summary["dependencies"],"Dependencies changed during checks")
    summary["status"]="indexing"

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-only",action="store_true",help="skip finite Python checks and data regeneration")
    args=parser.parse_args()
    summary={"status":"running","steps":[],"python":platform.python_version(),
             "system":platform.system(),"machine":platform.machine(),"lean_only":args.lean_only}
    save(OUT/"summary.json",summary)
    try:
        verify(args)
        save(OUT/"summary.json",summary)
        run("index",[sys.executable,"-B","scripts/catalog.py"])
        require((OUT/"Index.html").read_text().count("<details ")==summary["matched_named_theorems"],
                "Incomplete theorem index")
        summary["status"]="passed"
    except Exception as exc:
        summary.update(status="failed",reason=str(exc))
        print(str(exc),file=sys.stderr)
    finally:
        save(OUT/"summary.json",summary)
    if summary["status"]!="passed": raise SystemExit(1)
    print(f"PASS | {summary['modules']} modules | {summary['matched_named_theorems']} named theorems | "
          f"{summary['targets']} selected targets | reports/summary.json")
