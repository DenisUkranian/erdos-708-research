#!/usr/bin/env python3
"""Replay the December Lean sources and finite certificates."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent
DUAL = ROOT / "dual"
FOUNDATIONS = ROOT / "foundations"


def run(command, directory, env=None):
    print(f"[{directory.name}] {' '.join(map(str, command))}", flush=True)
    subprocess.run(command, cwd=directory, env=env, check=True)


def check_lean():
    lean = os.environ.get("LEAN", "lean")
    version = subprocess.check_output([lean, "--version"], cwd=DUAL, text=True)
    print(version.strip(), flush=True)
    if not re.search(r"\bversion 4\.30\.0\b", version):
        raise SystemExit("Use Lean 4.30.0 or set LEAN to its executable.")

    env = os.environ.copy()
    with TemporaryDirectory(prefix="erdos708-lean-") as temp:
        env["LEAN_PATH"] = os.pathsep.join(
            part for part in (temp, env.get("LEAN_PATH")) if part
        )
        base = DUAL / "RootedMixedFull.lean"
        run([lean, "-o", str(Path(temp) / "RootedMixedFull.olean"), base.name],
            DUAL, env)
        for path in sorted(DUAL.glob("*.lean")):
            if path != base:
                run([lean, path.name], DUAL, env)


def check_certificates():
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    for path in sorted(DUAL.glob("*.py")):
        run([sys.executable, path.name], DUAL, env)

    for relative in ("duality/check.py", "finite-bound/verify_708_h595.py",
                     "g9/replay.py"):
        path = FOUNDATIONS / relative
        run([sys.executable, path.name], path.parent, env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", nargs="?", choices=("all", "lean", "certificates"),
                        default="all")
    suite = parser.parse_args().suite
    if suite in ("all", "lean"):
        check_lean()
    if suite in ("all", "certificates"):
        check_certificates()
    print(f"All {suite} checks passed.", flush=True)


if __name__ == "__main__":
    main()
