#!/usr/bin/env python3
"""Replay all Lean modules here against the Mathlib 4.33.1 dependency cache.

Example: python3 replay_lean.py /path/to/begcdn/erdos-708
The supplied Lake project needs the pinned Mathlib dependency and its built
oleans. The checker rebuilds all local imports in a fresh temporary directory.
"""

import argparse
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PRIOR = HERE.parent / "formalization_2026_12_04"
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sources():
    local = {p.stem: p for p in sorted(HERE.glob("*.lean"))}
    if not local:
        raise SystemExit("There are no Lean sources to check.")
    available = {p.stem: p for p in PRIOR.glob("*.lean")}
    available.update(local)
    graph = {}
    todo = list(local)
    while todo:
        name = todo.pop()
        if name in graph:
            continue
        imports = re.findall(r"^import\s+([\w.]+)", available[name].read_text(), re.M)
        graph[name] = [item for item in imports if item in available]
        todo.extend(graph[name])
    return [available[name] for name in TopologicalSorter(graph).static_order()]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="Lake project with cached Mathlib 4.33.1")
    parser.add_argument("--lake", default="lake", help="Lake executable")
    args = parser.parse_args()
    project = args.project.resolve()
    manifest = json.loads((project / "lake-manifest.json").read_text())
    if not any(p["name"] == "mathlib" and p.get("rev") == MATHLIB_REV
               for p in manifest["packages"]):
        raise SystemExit(f"The Lake manifest must pin Mathlib to {MATHLIB_REV}.")

    def lake_output(*command):
        return subprocess.check_output([args.lake, "env", *command], cwd=project, text=True).strip()

    binary = Path(lake_output("lean", "--print-prefix")) / "bin" / "lean"
    version = subprocess.check_output([binary, "--version"], text=True).strip()
    if "version 4.33.1," not in version:
        raise SystemExit(f"Expected Lean 4.33.1, found {version}.")
    print(version, flush=True)
    dependency_path = lake_output("printenv", "LEAN_PATH")
    # Lake may return relative entries. Anchor them before changing directories.
    dependencies = [str((project / item).resolve()) for item in dependency_path.split(os.pathsep)]
    modules = sources()
    with TemporaryDirectory(prefix="erdos708-lean-") as scratch:
        work = Path(scratch)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([scratch, *dependencies]))
        for module in modules:
            shutil.copyfile(module, work / module.name)
            print(f"=== {module.stem} ===", flush=True)
            status = subprocess.run([binary, "-o", module.with_suffix(".olean").name, module.name],
                                    cwd=work, env=env, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            print(status.stdout, end="", flush=True)
            audits = re.findall(r"depends on axioms: \[([^\]]*)\]", status.stdout)
            unexpected = {a.strip() for audit in audits for a in audit.split(",")} - STANDARD_AXIOMS
            has_audit = audits or "does not depend on any axioms" in status.stdout
            if status.returncode or "declaration uses `sorry`" in status.stdout or unexpected or not has_audit:
                raise SystemExit(f"Lean or the axiom audit failed for {module.name}.")
    print(f"Passed {len(modules)} modules, including local dependencies.")


if __name__ == "__main__":
    main()
