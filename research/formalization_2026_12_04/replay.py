#!/usr/bin/env python3
"""Replay these modules against the pinned Erdos 708 Lean proof."""
import argparse
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

UPSTREAM = "bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f"
HERE = Path(__file__).resolve().parent
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="Built checkout of begcdn/erdos-708")
    parser.add_argument("--lake", default="lake", help="Lake executable")
    args = parser.parse_args()
    checkout = args.upstream.resolve()
    revision = subprocess.check_output(
        ["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True
    ).strip()
    if revision != UPSTREAM:
        raise SystemExit(f"Use upstream commit {UPSTREAM} (found {revision}).")
    if not (checkout / ".lake/build/lib/lean/PrizeStatement.olean").is_file():
        raise SystemExit("Build the pinned upstream checkout with lake build first.")

    lake = [args.lake, "env"]
    output = subprocess.check_output(lake + ["lean", "--version"], cwd=checkout, text=True)
    if "version 4.33.1" not in output:
        raise SystemExit(f"Expected Lean 4.33.1. Found {output.strip()}.")
    path = subprocess.check_output(lake + ["printenv", "LEAN_PATH"], cwd=checkout, text=True).strip()
    files = {file.stem: file for file in sorted(HERE.glob("*.lean"))}
    graph = {
        name: set(re.findall(r"^import\s+([\w.]+)", file.read_text(), flags=re.M)) & files.keys()
        for name, file in files.items()
    }
    modules = list(TopologicalSorter(graph).static_order())
    if not modules:
        raise SystemExit("The directory contains no Lean modules.")

    with TemporaryDirectory(prefix="erdos708-formalization-") as temp:
        for name in modules:
            command = lake + [
                "env", f"LEAN_PATH={temp}{os.pathsep}{path}", "lean",
                "-R", str(HERE), "-o", str(Path(temp) / f"{name}.olean"), str(files[name]),
            ]
            result = subprocess.run(command, cwd=checkout, text=True, capture_output=True)
            output = result.stdout + result.stderr
            print(f"=== {name} ===", flush=True)
            print(output, end="", flush=True)
            audits = re.findall(r"depends on axioms: \[([^\]]*)\]", output)
            forbidden = any({axiom.strip() for axiom in audit.split(",")} - STANDARD_AXIOMS
                            for audit in audits)
            has_audit = audits or "does not depend on any axioms" in output
            if result.returncode or "declaration uses `sorry`" in output or forbidden or not has_audit:
                raise SystemExit(f"Lean or the axiom audit failed for {name}.")
    print(f"Passed {len(modules)} modules on Lean 4.33.1.")


if __name__ == "__main__":
    main()
