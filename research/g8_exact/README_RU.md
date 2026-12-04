# Exact eight-source bound
For eight distinct integers at least 2 with maximum M, every interval of M consecutive positive integers contains at most eleven distinct positions whose product is divisible by the source product. The paper gives a witness requiring eleven positions. The upper bound uses g(7) ≤ 9, g(6) ≤ 8 and g(5) ≤ 6. The lower witness is unconditional. John Tripodo's result for five sources is cited in the paper (19 November 2026, https://hexagonmath.org/pdf/2611.00694v1). This is a computer-assisted result. Its analytic steps and dependencies have not all been formalized in Lean or independently refereed.

Run `python3 verify_all.py` in the package directory with Python 3.9+ and g++ supporting C++17. Keep assertions enabled. The verifier re-enumerates the reduced finite sources, compares all 57,515 distinct demand vectors, regenerates and checks 57,487 cumulative-gcd certificates, checks every residue class in the 28 remaining CRT cases, computes the exact witness optimum by integer dynamic programming, and checks the cutoff M ≥ 11538. Its final output is

```
ALL CHECKS PASS: upper g(8)<=11 conditional on g(7)<=9,g(6)<=8,g(5)<=6; lower g(8)>=11 unconditional
```

The PDF and TeX paper give the proof. The four C++ programs are enumerate.cpp, make_gcd_certificates.cpp, crt11.cpp and lower8.cpp under src/. The certificates/ directory contains the finite demands, the eleven-slot witnesses and the residual CRT list. The slot record format is `M D2 D3 D5 D7 11 h1 ... h11`. Each slot factor is at most M, their product has the required valuations, and gcd(h1 ... h(j−1), hj) ≤ floor(M/j). This allows a distinct position to be chosen for each successive slot. The exceptional instances use the exact shift residue classes.

To replay the seven-source dependency in the standalone package, extract dependencies/ERDOS_708_g7_equals_9_proof_only.zip and run `python3 g7_exact/verify_all.py` in G7_EQUALS_9_PROOF. In the browsable repository the seven-source package is under research/g7_exact/.
