"""Replay the pinned source files, compare audit logs and check the local proofs."""
import concurrent.futures as cf
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
BASE = Path(sys.argv[1]).resolve() / "lean"
MATHLIB = Path(sys.argv[2]).resolve()
WORK = Path(sys.argv[3]).resolve()
OUTPUT = WORK / "olean"
OUTPUT.mkdir()
JOBS = int(os.environ.get("JOBS", "4"))
AUDITS = {"AuditStrict": "strict", "AuditLimit": "limit", "AuditSquareRoot": "square-root"}
VERSION = subprocess.check_output(["lean", "--version"], text=True).strip()
if "version 4.30.0," not in VERSION or "d024af099ca4bf2c86f649261ebf59565dc8c622" not in VERSION:
    sys.exit("Expected Lean 4.30.0, got " + VERSION)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inventory(paths, root):
    rows = sorted(f"{sha(p)}  {p.relative_to(root).as_posix()}\n" for p in paths)
    return hashlib.sha256("".join(rows).encode()).hexdigest()


external = list((BASE / "src").glob("*.lean"))
upstream = external + [BASE / "audit" / (name + ".lean") for name in AUDITS]
logs = {n: BASE / "audit" / (v + "-replay.txt") for n, v in AUDITS.items()}
if len(external) != 241 or inventory(upstream + list(logs.values()), BASE) != (
    "ec27bf7e0e0748086ff7931d24f7c7c240d7438d9f59e03aa93ebde2a7c9970b"
):
    sys.exit("The research sources or the reference transcripts differ from 9726e36")
if sha(MATHLIB / "lake-manifest.json") != "1ffeaefb8feffb4ea9c4826b952882bfc54df39fd8c9952acb066eccb841b1a8":
    sys.exit("Unexpected Mathlib dependency manifest")
packages = [MATHLIB, *sorted((MATHLIB / ".lake" / "packages").glob("*"))]
os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [OUTPUT] + [
    p / ".lake" / "build" / "lib" / "lean" for p in packages
]))


def compile_one(path):
    args = ["lean", "-R", str(path.parent), "-o", str(OUTPUT / (path.stem + ".olean"))]
    if path.parent != BASE / "src":
        args.append("-DwarningAsError=true")
    proc = subprocess.run([*args, str(path)], text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, cwd=HERE)
    if proc.returncode:
        sys.exit(f"Compilation failed for {path.name}\n{proc.stdout}")
    if path.stem in logs and logs[path.stem].read_bytes() != proc.stdout.encode():
        sys.exit("Unexpected log for " + path.name + "\n" + proc.stdout)
    return proc.stdout


def replay(files):
    sources = {p.stem: p for p in files}
    if len(sources) != len(files):
        sys.exit("Duplicate module name")
    edges = {n: set(re.findall(r"^import ([\w]+)", p.read_text(), re.M)) & sources.keys()
             for n, p in sources.items()}
    closure = {}
    while len(closure) != len(edges):
        count = len(closure)
        for name, deps in edges.items():
            if deps <= closure.keys():
                closure[name] = deps.union(*(closure[x] for x in deps))
        if count == len(closure):
            sys.exit("Import cycle")

    def priority(n):
        return (n in closure.get("CapShiftCross", set()) or n == "CapShiftCross",
                sum(n in c for c in closure.values()), n)

    pending = set(edges)
    active, result = {}, {}
    with cf.ThreadPoolExecutor(JOBS) as pool:
        while pending or active:
            ready = sorted((n for n in pending if edges[n] <= result.keys()),
                           key=priority, reverse=True)
            for n in ready[:JOBS-len(active)]:
                pending.remove(n)
                active[pool.submit(compile_one, sources[n])] = n
            for f in cf.wait(active, return_when=cf.FIRST_COMPLETED)[0]:
                n = active.pop(f)
                result[n] = f.result()
                if len(result) % 20 == 0 or len(result) == len(files):
                    print(f"Built {len(result)}/{len(files)} modules", file=sys.stderr, flush=True)
    return result


replay(upstream)
local = sorted(HERE.glob("*.lean"))
for p in local:
    if re.search(r"\b(sorry|admit|sorryAx|native_decide)\b|^\s*axiom\s", p.read_text(), re.M):
        sys.exit("Disallowed proof shortcut in " + p.name)
report = replay(local)["Audit708"]
audit = (HERE / "Audit708.lean").read_text()
checks = re.findall(r"^#print axioms (\S+)", audit, re.M)
if not checks or "sorryAx" in report:
    sys.exit("Missing or incomplete audit")
for decl in checks:
    if not re.search(r"^'" + re.escape(decl) +
                     r"' depends on axioms: \[propext,\s+(?:Classical\.choice,\s+)?Quot\.sound\]$",
                     report, re.M):
        sys.exit("Unexpected axiom list for " + decl + "\n" + report)
print(VERSION)
print("Mathlib c5ea00351c28e24afc9f0f84379aa41082b1188f")
print("DenisUkranian/erdos-708-research 9726e364d0d1a15eb68c1f048c9fec614e08848c")
print("241 upstream modules. All 3 upstream audit logs matched exactly.")
print(f"{len(local)} local modules, including Audit708. {len(checks)} axiom reports.")
print("Local Lean inventory SHA-256", inventory(local, HERE))
print(report, end="")

sys.stdout.flush()
# Bound the number of loaded Lean environments on small review machines.
for start in range(0, len(local), 4):
    batch = [p.stem for p in local[start:start+4]]
    subprocess.run(["leanchecker", "-v", *batch], check=True, cwd=HERE,
                   env={**os.environ, "LEAN_NUM_THREADS": "1"}, stdout=sys.stderr)
