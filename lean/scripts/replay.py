#!/usr/bin/env python3
"""Replay the finite Python certificates. Emit a single JSON report."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ARCHIVE = Path(__file__).resolve().parents[1] / "certificates"
MANIFEST_SHA256 = "58d8d4a40bf2573d119fb4cb1ed72c55227cefa7903e60e7b43b4e88b1157618"
CHECKS = (
    "indices", "scaled_indices", "table", "independent", "mix-one", "mix",
    "separation", "fixedgain", "extensions", "twolevel",
)
WITNESSES = {"p.5813.json": "mix-one", "p.3821.json": "mix"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load():
    """Verify the pinned manifest and all referenced files before execution."""
    manifest = (ARCHIVE / "SHA256SUMS").read_bytes()
    require(sha(manifest) == MANIFEST_SHA256, "Unexpected manifest")
    entries = [line.split("  ") for line in manifest.decode("ascii").splitlines()]
    expected = {"README.md", *WITNESSES}
    expected.update(name + ext for name in CHECKS for ext in (".py", ".log"))
    require(len(entries) == len(expected) and {f for _, f in entries} == expected,
            "Unexpected inventory in SHA256SUMS")
    files = {}
    for digest, name in entries:
        data = (ARCHIVE / name).read_bytes()
        require(sha(data) == digest, f"SHA-256 mismatch for {name}")
        files[name] = data
    return files


def run(files, name, altered=None):
    """Run one original script with only the two JSON files beside it."""
    with tempfile.TemporaryDirectory(prefix="tin-replay-") as directory:
        work = Path(directory)
        script = name + ".py"
        (work / script).write_bytes(files[script])
        for witness in WITNESSES:
            data = (altered or {}).get(witness, files[witness])
            (work / witness).write_bytes(data)
        # Emit the archived LF bytes even on a host with CRLF text streams.
        launch = ("import sys,runpy; sys.stdout.reconfigure(newline='\\n'); "
                  "runpy.run_path(sys.argv[1],run_name='__main__')")
        result = subprocess.run(
            [sys.executable, "-I", "-S", "-B", "-X", "utf8", "-c", launch, script],
            cwd=work, stdin=subprocess.DEVNULL, capture_output=True, timeout=300,
        )
        if not altered:
            for witness in WITNESSES:
                require((work / witness).read_bytes() == files[witness],
                        f"{script} changed {witness}")
        return result


def negative_controls(files, witness, name):
    # Break a_0 > 0 in every copy of one geometry. Preserve aggregation,
    # record counts, triple counts, weights and the remaining coordinates.
    records = json.loads(files[witness])
    first = records[0][1]
    copies = [path for _, path in records if path == first]
    for path in copies:
        path[0][0] = 0
    changed = {witness: json.dumps(records, separators=(",", ":")).encode("ascii")}
    for checker, line in (
        ("independent", b"assert hashlib.sha256(data).hexdigest() == digest"),
        (name, b"assert 0<a<D*L and 0<=s<=c<=D"),
    ):
        result = run(files, checker, changed)
        require(result.returncode == 1 and line in result.stderr
                and result.stderr.rstrip().endswith(b"AssertionError"),
                f"{checker}.py did not reject altered {witness} at the expected assertion")


def audit(report):
    require(__debug__, "Use Python with assertions enabled")
    files = load()
    report["manifest_sha256"] = MANIFEST_SHA256
    report["files_verified"] = len(files)
    report["witness_sha256"] = {f: sha(files[f]) for f in WITNESSES}
    for name in CHECKS:
        result = run(files, name)
        require(result.returncode == 0 and not result.stderr,
                f"{name}.py exited {result.returncode}: "
                + result.stderr[-600:].decode("utf-8", errors="replace"))
        require(result.stdout == files[name + ".log"], f"Output differs from {name}.log")
        report["matched_logs"].append(name + ".log")
    for witness, checker in WITNESSES.items():
        negative_controls(files, witness, checker)
        report["rejected_tampering"][witness] = ["sha256", "initial_vertex"]
        require((ARCHIVE / witness).read_bytes() == files[witness],
                f"Source data changed during replay: {witness}")
    report["status"] = "pass"


def main():
    report = {
        "status": "fail", "python": sys.version.split()[0], "checks": len(CHECKS),
        "matched_logs": [], "rejected_tampering": {},
    }
    try:
        audit(report)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        report["error"] = str(error)
    print(json.dumps(report, sort_keys=True, separators=(",", ":")))
    return 0 if report["status"] == "pass" else 1


if __name__ == "__main__":
    sys.exit(main())
