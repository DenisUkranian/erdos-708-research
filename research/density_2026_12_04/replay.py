"""Rebuild each verifier, replay its integer traversals and verify interval coverage."""

import os
import re
import subprocess
import tempfile
from pathlib import Path

DIRECTORY = Path(__file__).resolve().parent
RECORD = re.compile(r"PASS density=(\d+)\.\.(\d+) low_mean=([01]) nodes=(\d+) schur_nodes=(\d+)")


def main():
    threads = int(os.environ.get("DENSITY_THREADS", "1"))
    if threads < 1:
        raise ValueError("DENSITY_THREADS must be a positive integer")
    flags = ["-std=c++17", "-O3"]
    run_env = os.environ.copy()
    if threads > 1:
        flags.append("-fopenmp")
        run_env["OMP_NUM_THREADS"] = str(threads)
    specification = (DIRECTORY / "replay.txt").read_text().splitlines()
    low_endpoint = int(specification[0].removeprefix("threshold/10000: "))
    coverings = [[], []]
    with tempfile.TemporaryDirectory() as build:
        executables = {}
        for line in specification[1:]:
            if not line.strip():
                continue
            source, expected = line.split("  ", 1)
            match = RECORD.fullmatch(expected)
            if match is None:
                raise ValueError(f"Invalid replay line: {line}")
            lo, hi, branch, _, _ = match.groups()
            if source not in executables:
                binary = Path(build) / Path(source).stem
                subprocess.run([os.environ.get("CXX", "c++"), *flags,
                                str(DIRECTORY / source), "-o", str(binary)], check=True)
                executables[source] = binary
            result = subprocess.check_output([executables[source], lo, hi, branch, "--round-upper"],
                                             text=True, env=run_env).strip()
            if result != expected:
                raise RuntimeError(f"Expected {expected!r}, received {result!r}")
            coverings[int(branch)].append((int(lo), int(hi)))
            print(result, flush=True)
    for branch, bands in enumerate(coverings):
        covered = low_endpoint
        for lo, hi in sorted(bands):
            if lo > covered:
                raise RuntimeError(f"Gap above {covered} in branch {branch}")
            covered = max(covered, hi)
        if covered < 3920:
            raise RuntimeError(f"Branch {branch} ends at {covered}")
    print(f"PASS: both closed branch coverings reach from {low_endpoint}/10000 to 3920/10000")


if __name__ == "__main__":
    main()
