/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Dunkley
-/
module

public import Locking.Basic
public import Locking.Families

/-!
# Locking

When does a finite Kuramoto population phase-lock?

* `Locking.locks_iff`: the existence criterion for every `N` and every set of frequencies.
* `Locking.spread_le_of_locks`, `Locking.locks_of_spread_le`: with `D` the largest difference
  between two natural frequencies, the threshold lies between `N D / (2 (N - 1))` and `D`.
* `Locking.abs_dev_le_of_locks`, `Locking.locks_of_two_mul_le`: it also lies between
  `max |ω_i - mean ω|` and twice that.
* `Locking.centred_bound`: among frequencies with a given spread, two outliers with all the
  other oscillators midway between them lock most easily; `Locking.three_lower` is the
  resulting sharp bound `K ≥ κ₃ D / 2` for three oscillators.
* `Locking.locks_two`: two oscillators lock if and only if `|ω₀ - ω₁| ≤ K`.
* `Locking.locks_twoCluster`: a population with two frequency values locks if and only if
  the spread is at most `K`.
* `Locking.locks_three`: three equally spaced oscillators lock if and only if
  `√((69 - 11 √33) / 2) Δ ≤ K`.
* `Locking.locks_four`: four equally spaced oscillators lock if and only if
  `√((595 + 73 √73) / 216) Δ ≤ K`.
-/
