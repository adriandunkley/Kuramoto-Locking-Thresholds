# Kuramoto-Locking-Thresholds

Lean 4 proofs, with Mathlib, about when a finite Kuramoto population phase-locks:

    θ_i' = ω_i + (K/N) Σ_j sin(θ_j - θ_i),   i = 1, …, N.

A state is phase-locked when every oscillator has the same instantaneous frequency. The
repository proves the existence criterion for every `N` and every set of natural
frequencies, classical sharp bounds on the threshold, and exact thresholds for four families. The contribution is formal verification, not discovery of the classical thresholds.

There are 45 theorems in 1,314 lines. A source audit found no unproved placeholders (`sorry` does not occur), no
axiom is added, and every theorem depends only on Lean's three standard axioms.

Paper: [`paper/main.pdf`](paper/main.pdf) (source in `paper/main.tex`).

![Research overview](figures/repository-banner.svg)

**Status:** Research preprint and reproducibility package. Original builds are reported by the author; a fresh CI kernel check is not yet confirmed.

## Main results

Write `d_i = ω_i - mean ω` and `D` for the largest difference between two natural
frequencies.

* **Criterion** (Aeyels–Rogge, Mirollo–Strogatz, Verwoerd–Mason). `K > 0` locks `ω` if and
  only if `N u² ≤ K Σ_i √(u² - d_i²)` for some `u > 0` with `|d_i| ≤ u` for all `i`.
* **Upper bound.** `K ≥ D` always locks, and a population with only two frequency values
  locks if and only if `D ≤ K`, whatever the sizes of the two groups.
* **Lower bound.** Locking forces `N D ≤ 2 (N - 1) K`. More sharply, two outliers with all other frequencies at their midpoint attain the minimum threshold at fixed spread, a known result (Dörfler and Bullo, 2014, Lemma 6.4). The formal midpoint inequality gives `K ≥ κ₃ D / 2` for three oscillators.
* **Three equally spaced oscillators** with spacing `Δ` lock if and only if
  `K ≥ √((69 - 11 √33) / 2) Δ`; the constant is `1.70438`.
* **Four equally spaced oscillators** lock if and only if
  `K ≥ √((595 + 73 √73) / 216) Δ`; the constant is `2.37533`.

```lean
theorem locks_iff (hN : 0 < N) {K : ℝ} (hK : 0 < K) (ω : Fin N → ℝ) :
    Locks K ω ↔ ∃ u : ℝ, 0 < u ∧ (∀ i, |dev ω i| ≤ u) ∧
      N * u ^ 2 ≤ K * ∑ i, √(u ^ 2 - dev ω i ^ 2)

theorem locks_of_spread_le (hN : 0 < N) {K : ℝ} (hK : 0 < K) {ω : Fin N → ℝ}
    (h : ∀ i j, ω i - ω j ≤ K) : Locks K ω

theorem locks_three {K : ℝ} (hK : 0 < K) (c : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Locks K ![c + Δ, c, c - Δ] ↔ √((69 - 11 * √33) / 2) * Δ ≤ K

theorem three_lower {K : ℝ} (hK : 0 < K) {ω : Fin 3 → ℝ} (h : Locks K ω) {i j : Fin 3}
    (hij : i ≠ j) : kappa3 * ((ω i - ω j) / 2) ≤ K
```

## What is proved

| Result | Lean name | File |
|---|---|---|
| A locked configuration rotates rigidly at the mean frequency | `locked_solution`, `freq_eq_mean` | `Basic` |
| Existence criterion | `locks_iff`, `Locks.mono` | `Basic` |
| `K ≥ D` suffices; `N D ≤ 2 (N - 1) K` and `max |d_i| ≤ K` are necessary | `locks_of_spread_le`, `spread_le_of_locks`, `abs_dev_le_of_locks` | `Basic` |
| Reduction to two outliers and a centred bulk | `sqrt_add_sqrt_le`, `centred_bound` | `Basic` |
| Two oscillators (Adler's condition) | `locks_two` | `Families` |
| Two frequency values, any split | `locks_twoCluster`, `locks_fast` | `Families` |
| Three equally spaced; sharp lower bound for three | `locks_three`, `kappa3_eq`, `three_lower` | `Families` |
| Four equally spaced | `locks_four`, `four_factor` | `Families` |

All names live in the namespace `Locking`.

## What is not proved

* Stability of the locked state. The theorems are about the existence of an equilibrium in
  the rotating frame; stability is in Aeyels and Rogge (2004) and Mirollo and Strogatz
  (2005).
* That the locking couplings form a closed half-line for arbitrary frequencies. It holds in
  each family treated here, where the threshold is explicit.
* The general sharp lower-bound formula `c_N` for `N ≥ 4` (now derived analytically in the manuscript, with prior attribution).
* The comparison with Garijo, Gómez and Arenas (2026), version 3, is analytical and numerical, not formal. It distinguishes their original Theorem B bound from the Section 4.4 refinement.

## Verification status

The original development reports successful Lean builds and kernel replay. The editorial review reran the symbolic suite and audited the source; a fresh Lean build is still required. See `REVIEW.md` for the exact review scope.

## Build and check

Requires [elan](https://github.com/leanprover/elan). The Lean version and the Mathlib
revision are pinned in `lean-toolchain` and `lake-manifest.json`.

```bash
lake exe cache get   # download prebuilt Mathlib
lake build           # builds the proofs and runs the axiom audit
```

`lake build` also compiles `Audit.lean`, which asks Lean for the axioms behind all 45
theorems and fails unless every answer is exactly `[propext, Classical.choice, Quot.sound]`.

To re-verify the compiled proofs with the kernel alone:

```bash
for m in Locking.Basic Locking.Families Locking; do
  lake env leanchecker $m
done
```

## Independent tests

These do not use Lean. They exist to catch a theorem whose statement is not the intended one.

```bash
pip install -r validation/requirements.txt
python validation/symbolic_check.py    # 17 checks with SymPy
python validation/numerical_check.py   # direct search for locked states, dynamics, figures
```

The direct root-search test uses damped Newton iteration and bisection; other numerical tests use the scalar criterion. `validation/results.json` and
`validation/symbolic_results.json` hold the output of the last run.

## Layout

```
Locking/Basic.lean      the model, the criterion, the bounds
Locking/Families.lean   exact thresholds for two, three and four oscillators and two groups
Audit.lean              axiom audit
validation/             SymPy and SciPy tests
paper/                  LaTeX source, figures and PDF
```

## Use of AI

Claude (Anthropic; model identified in the original research notes as Claude Fable 5.2) generated the Lean code, validation scripts and manuscript draft. ChatGPT assisted with literature verification, editorial revision and supplementary mathematical checks. Adrian Dunkley is responsible for the final research.

## Citation

See `CITATION.cff`.

## Licence

Apache 2.0. See `LICENSE`.
