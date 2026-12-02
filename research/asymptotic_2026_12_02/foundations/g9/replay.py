"""Rebuild the two-high-prime frontier and require the complete audited counts."""
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parent
expected = (
    "NINE=15633604 LEFT9=0 EIGHT=10411125 LEFT8=0\n"
    "ROWS EXCLUDED=23997 REMAIN=0 MAX=0 PAIRS FAILED=0 ALL PAIRS=26897751 "
    "PASSED=569957 TRIPLE=283065\n"
)
with tempfile.TemporaryDirectory() as tmp:
    program = Path(tmp) / "verify"
    subprocess.run(["g++", "-O3", "-std=c++17", str(root / "verify.cpp"), "-o", str(program)], check=True)
    result = subprocess.run([str(program)], check=True, text=True, capture_output=True)
    if result.stdout or result.stderr != expected:
        raise SystemExit(f"Unexpected census\n{result.stdout}\n{result.stderr}")
    print(result.stderr, end="")
