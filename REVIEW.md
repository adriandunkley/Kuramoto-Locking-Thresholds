# Pre-publication review — 6 December 2026

Author: Adrian Dunkley. Editorial and validation review assisted by ChatGPT. The revised package is a preprint candidate, not a fresh Lean certification or a journal acceptance.

## Changes and sources

- Re-read Garijo, Gómez and Arenas, arXiv:2604.14772v3 (15 July 2026), https://arxiv.org/html/2604.14772v3, Eqs. (1)–(2), Theorem B/Eq. (10), and Section 4.4/Eqs. (13)–(14). Distinguished original and refined scalar bounds; removed unsupported inference of a 100-oscillator example.
- Prior attribution: Dörfler and Bullo, Automatica 50 (2014), Lemma 6.4 and Corollary 6.7, https://doi.org/10.1016/j.automatica.2014.04.012. The tripolar extremum and sharp constant are established results; the paper contributes formalization and proof methods. No novelty claim for radicals.
- Removed the unverified attribution of 1.70 to Maistrenko et al. (2004). Publisher abstract confirms the topic but not this number: https://doi.org/10.1103/PhysRevLett.93.084102.
- Added a classical compactness proof of threshold attainment for D>0, the general closed form for the tripolar minimum, and its equality condition. None is a new Lean theorem. Supplementary tests across N=2..100, 396 fixed-spread draws and 396 same-sign polytope cases passed.
- Corrected K>0 and u>0 hypotheses and clarified that stability and attraction are not formalized. Distinguished direct root search from tests using the criterion. Expanded the AI disclosure.

## Reproducibility

- Original Lean files, axiom audit, dependency pins, original validation code and recorded outputs, figures and licence: byte-for-byte unchanged (see `ORIGINAL_SHA256.json`, 19 files).
- Source audit: 45 theorem/lemma declarations; 45 matching audit entries; no detected sorry/admit/native_decide or new axioms in proof sources. This is not kernel replay.
- Symbolic rerun: PASS (17 checks).
- Numerical rerun: PASS, entire script exited 0 (12 named PASS results). Re-run output is separate from original results.
- Supplementary analytical checks: PASS. See `validation/review_checks.py` and `validation/review_checks.json`.
- LaTeX PDF compiled twice with no remaining cross-reference warnings. Original source and author details preserved; prose and analytical additions revised.
- Fresh Lean kernel verification: NOT RUN (Lean/elan/lake absent from environment). Original manuscript reports successful builds. A clean pinned-toolchain CI build and axiom audit are required before public release.
- Destination repository subsequently confirmed: https://github.com/adriandunkley/Kuramoto-Locking-Thresholds. This import is a research preprint candidate, not an independently kernel-certified release.

## Editorial quality scores

| Category | Before /20 | After /20 |
|---|---:|---:|
| Academic precision | 15 | 19 |
| Clarity and concision | 16 | 19 |
| Natural academic language | 15 | 19 |
| Structure and flow | 17 | 18 |
| Evidence and claim discipline | 12 | 19 |
| Total | 75 | 94 |

These are reviewer-assigned editorial rubric scores, not estimates of AI authorship or detection probabilities. The main changes concern claim scope, source attribution, precision, and removal of conversational filler. Prior literature cannot establish exhaustive novelty. All AI contributions are disclosed.
