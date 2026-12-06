/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Dunkley
-/
module

public import Locking.Basic

/-!
# Exact locking thresholds

Four families of natural frequencies for which the criterion `locks_iff` can be solved in
closed form.

* `locks_two`: two oscillators lock if and only if `|ω₀ - ω₁| ≤ K` (Adler's condition).
* `locks_twoCluster`: if the natural frequencies take two values that differ by `D`, the
  population locks if and only if `D ≤ K`, whatever the sizes of the two clusters. The
  threshold is the frequency spread. `locks_fast` is the case of one fast oscillator.
* `locks_three`: three equally spaced oscillators, with spacing `Δ`, lock if and only if
  `√((69 - 11 √33) / 2) Δ ≤ K`. The constant is `1.70437…`.
* `locks_four`: four equally spaced oscillators lock if and only if
  `√((595 + 73 √73) / 216) Δ ≤ K`. The constant is `2.37532…`.
-/

@[expose] public section

open Finset Real

namespace Locking

variable {N : ℕ}

/-! ### Two oscillators -/

theorem dev_two (ω : Fin 2 → ℝ) :
    dev ω 0 = (ω 0 - ω 1) / 2 ∧ dev ω 1 = -((ω 0 - ω 1) / 2) := by
  constructor <;> simp [dev, mean, Fin.sum_univ_two] <;> ring

/-- **Adler's condition.** Two oscillators lock if and only if their detuning is at most `K`. -/
theorem locks_two {K : ℝ} (hK : 0 < K) (ω : Fin 2 → ℝ) : Locks K ω ↔ |ω 0 - ω 1| ≤ K := by
  obtain ⟨hd0, hd1⟩ := dev_two ω
  constructor
  · intro h
    obtain ⟨u, hu0, hdu, hle⟩ := (locks_iff (by norm_num) hK ω).mp h
    rw [Fin.sum_univ_two, hd0, hd1, neg_sq] at hle
    have hdu0 := hdu 0
    rw [hd0] at hdu0
    obtain ⟨y, hy⟩ : ∃ y, y = √(u ^ 2 - ((ω 0 - ω 1) / 2) ^ 2) := ⟨_, rfl⟩
    have hy0 : 0 ≤ y := by
      rw [hy]
      exact Real.sqrt_nonneg _
    have hnn : 0 ≤ u ^ 2 - ((ω 0 - ω 1) / 2) ^ 2 := by
      have h1 := abs_le.mp hdu0
      nlinarith
    have hy2 : y ^ 2 = u ^ 2 - ((ω 0 - ω 1) / 2) ^ 2 := by
      rw [hy, Real.sq_sqrt hnn]
    rw [← hy] at hle
    push_cast at hle
    have hsq : (ω 0 - ω 1) ^ 2 ≤ K ^ 2 := by nlinarith [sq_nonneg (K - 2 * y)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hK.le)
  · intro h
    refine locks_of_two_mul_le (by norm_num) hK (m := |ω 0 - ω 1| / 2) (fun i => ?_) (by linarith)
    fin_cases i
    · change |dev ω 0| ≤ _
      rw [hd0, abs_div, abs_two]
    · change |dev ω 1| ≤ _
      rw [hd1, abs_neg, abs_div, abs_two]

/-! ### Two clusters -/

/-- Frequencies taking two values: the oscillators in `S` are faster than the rest by `D`. -/
noncomputable def twoCluster (S : Finset (Fin N)) (c D : ℝ) : Fin N → ℝ :=
  fun i => if i ∈ S then c + D else c

theorem mean_twoCluster (hN : 0 < N) (S : Finset (Fin N)) (c D : ℝ) :
    mean (twoCluster S c D) = c + S.card * D / N := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h : ∀ i, twoCluster S c D i = c + if i ∈ S then D else 0 := by
    intro i
    rw [twoCluster]
    split_ifs <;> ring
  simp only [mean, h, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_mem, univ_inter]
  field_simp

theorem dev_twoCluster_mem (hN : 0 < N) (S : Finset (Fin N)) (c D : ℝ) {i : Fin N}
    (hi : i ∈ S) : dev (twoCluster S c D) i = ((N : ℝ) - S.card) * (D / N) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [dev, mean_twoCluster hN]
  simp only [twoCluster, hi, ↓reduceIte]
  field_simp
  ring

theorem dev_twoCluster_notMem (hN : 0 < N) (S : Finset (Fin N)) (c D : ℝ) {i : Fin N}
    (hi : i ∉ S) : dev (twoCluster S c D) i = -(S.card * (D / N)) := by
  rw [dev, mean_twoCluster hN]
  simp only [twoCluster, hi, ↓reduceIte]
  ring

theorem sum_sqrt_twoCluster (hN : 0 < N) (S : Finset (Fin N)) (c D u : ℝ) :
    ∑ i, √(u ^ 2 - dev (twoCluster S c D) i ^ 2)
      = S.card * √(u ^ 2 - (((N : ℝ) - S.card) * (D / N)) ^ 2)
        + ((N : ℝ) - S.card) * √(u ^ 2 - (S.card * (D / N)) ^ 2) := by
  have h1 : ∀ i ∈ S, √(u ^ 2 - dev (twoCluster S c D) i ^ 2)
      = √(u ^ 2 - (((N : ℝ) - S.card) * (D / N)) ^ 2) := by
    intro i hi
    rw [dev_twoCluster_mem hN S c D hi]
  have h2 : ∀ i ∈ Sᶜ, √(u ^ 2 - dev (twoCluster S c D) i ^ 2)
      = √(u ^ 2 - (S.card * (D / N)) ^ 2) := by
    intro i hi
    rw [dev_twoCluster_notMem hN S c D (mem_compl.mp hi), neg_sq]
  have hcard : S.card ≤ N := by simpa using card_le_univ S
  rw [← sum_add_sum_compl S, sum_congr rfl h1, sum_congr rfl h2, sum_const, sum_const,
    card_compl, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hcard]

/-- **Two clusters.** If the oscillators in a set `S`, neither empty nor everything, are faster
than all the others by `D ≥ 0`, the population locks if and only if `D ≤ K`. The threshold is
the frequency spread, whatever the sizes of the two clusters. -/
theorem locks_twoCluster (hN : 0 < N) {K : ℝ} (hK : 0 < K) (S : Finset (Fin N))
    (hS : S.Nonempty) (hS' : S ≠ univ) (c : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    Locks K (twoCluster S c D) ↔ D ≤ K := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨i₁, hi₁⟩ := hS
  obtain ⟨i₂, hi₂⟩ : ∃ i, i ∉ S := by
    by_contra hcon
    push Not at hcon
    exact hS' (eq_univ_of_forall hcon)
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = S.card := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (N : ℝ) - S.card := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = D / N := ⟨_, rfl⟩
  have hp1 : 1 ≤ p := by
    rw [hp]
    exact_mod_cast card_pos.mpr ⟨i₁, hi₁⟩
  have hq1 : 1 ≤ q := by
    have hlt : S.card < N := by
      have h := card_lt_card (ssubset_univ_iff.mpr hS')
      simpa using h
    have h2 : (S.card : ℝ) + 1 ≤ N := by exact_mod_cast hlt
    rw [hq]
    linarith
  have ha0 : 0 ≤ a := by
    rw [ha]
    positivity
  have hDa : D = (p + q) * a := by
    rw [ha, hp, hq]
    field_simp
    ring
  have hNpq : (N : ℝ) = p + q := by
    rw [hp, hq]
    ring
  rw [locks_iff hN hK]
  constructor
  · rintro ⟨u, hu0, hdu, hle⟩
    rw [sum_sqrt_twoCluster hN, ← ha, ← hq, ← hp] at hle
    rcases ha0.eq_or_lt with h0 | hapos
    · rw [hDa, ← h0, mul_zero]
      exact hK.le
    · have hdu1 := hdu i₁
      rw [dev_twoCluster_mem hN S c D hi₁, ← ha, ← hq, abs_of_nonneg (by positivity)] at hdu1
      have hdu2 := hdu i₂
      rw [dev_twoCluster_notMem hN S c D hi₂, ← ha, ← hp, abs_neg,
        abs_of_nonneg (by positivity)] at hdu2
      obtain ⟨P, hP⟩ : ∃ P, P = √(u ^ 2 - (q * a) ^ 2) := ⟨_, rfl⟩
      obtain ⟨Q, hQ⟩ : ∃ Q, Q = √(u ^ 2 - (p * a) ^ 2) := ⟨_, rfl⟩
      have hP2 : P ^ 2 = u ^ 2 - (q * a) ^ 2 := by
        rw [hP, Real.sq_sqrt (by nlinarith [mul_nonneg (by linarith : 0 ≤ q) ha0])]
      have hQ2 : Q ^ 2 = u ^ 2 - (p * a) ^ 2 := by
        rw [hQ, Real.sq_sqrt (by nlinarith [mul_nonneg (by linarith : 0 ≤ p) ha0])]
      rw [← hP, ← hQ] at hle
      -- Cauchy–Schwarz, then a perfect square
      have cs : (p * P + q * Q) ^ 2 ≤ (p ^ 2 + q ^ 2) * (P ^ 2 + Q ^ 2) := by
        nlinarith [sq_nonneg (p * Q - q * P)]
      have h4 : ((p * P + q * Q) * a) ^ 2 ≤ (u ^ 2) ^ 2 := by
        calc ((p * P + q * Q) * a) ^ 2 = (p * P + q * Q) ^ 2 * a ^ 2 := by ring
          _ ≤ (p ^ 2 + q ^ 2) * (P ^ 2 + Q ^ 2) * a ^ 2 :=
              mul_le_mul_of_nonneg_right cs (sq_nonneg a)
          _ = (u ^ 2) ^ 2 - (u ^ 2 - (p ^ 2 + q ^ 2) * a ^ 2) ^ 2 := by
              rw [hP2, hQ2]
              ring
          _ ≤ (u ^ 2) ^ 2 := by nlinarith [sq_nonneg (u ^ 2 - (p ^ 2 + q ^ 2) * a ^ 2)]
      have h5 : (p * P + q * Q) * a ≤ u ^ 2 := (abs_le_of_sq_le_sq' h4 (sq_nonneg u)).2
      have hu2 : 0 < u ^ 2 := by positivity
      have h6 : (N : ℝ) * u ^ 2 * a ≤ K * u ^ 2 := by
        calc (N : ℝ) * u ^ 2 * a ≤ K * (p * P + q * Q) * a :=
              mul_le_mul_of_nonneg_right hle hapos.le
          _ = K * ((p * P + q * Q) * a) := by ring
          _ ≤ K * u ^ 2 := mul_le_mul_of_nonneg_left h5 hK.le
      have h7 : (N : ℝ) * a ≤ K := by
        by_contra hcon
        have hlt : K < N * a := not_le.mp hcon
        nlinarith [mul_lt_mul_of_pos_right hlt hu2]
      rw [hDa, ← hNpq]
      exact h7
  · intro hDK
    rcases ha0.eq_or_lt with h0 | hapos
    · have hD0 : D = 0 := by rw [hDa, ← h0, mul_zero]
      have hdev : ∀ i, dev (twoCluster S c D) i = 0 := by
        intro i
        by_cases hi : i ∈ S
        · rw [dev_twoCluster_mem hN S c D hi, hD0]
          simp
        · rw [dev_twoCluster_notMem hN S c D hi, hD0]
          simp
      refine ⟨K, hK, fun i => ?_, ?_⟩
      · rw [hdev i, abs_zero]
        exact hK.le
      · have hsq : √(K ^ 2 - (0 : ℝ) ^ 2) = K := by
          rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hK.le]
        simp only [hdev, hsq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact le_of_eq (by ring)
    · obtain ⟨r, hr⟩ : ∃ r, r = √(p ^ 2 + q ^ 2) := ⟨_, rfl⟩
      have hr2 : r ^ 2 = p ^ 2 + q ^ 2 := by
        rw [hr, Real.sq_sqrt (by positivity)]
      have hr0 : 0 < r := by
        rw [hr]
        exact Real.sqrt_pos.mpr (by positivity)
      have hrp : p ≤ r := by
        rw [hr]
        exact (Real.le_sqrt' (by linarith)).mpr (by nlinarith)
      have hrq : q ≤ r := by
        rw [hr]
        exact (Real.le_sqrt' (by linarith)).mpr (by nlinarith)
      refine ⟨a * r, by positivity, fun i => ?_, ?_⟩
      · by_cases hi : i ∈ S
        · rw [dev_twoCluster_mem hN S c D hi, ← ha, ← hq, abs_of_nonneg (by positivity)]
          nlinarith
        · rw [dev_twoCluster_notMem hN S c D hi, ← ha, ← hp, abs_neg,
            abs_of_nonneg (by positivity)]
          nlinarith
      · rw [sum_sqrt_twoCluster hN, ← ha, ← hq, ← hp]
        have e1 : (a * r) ^ 2 - (q * a) ^ 2 = (p * a) ^ 2 := by
          rw [mul_pow, hr2]
          ring
        have e2 : (a * r) ^ 2 - (p * a) ^ 2 = (q * a) ^ 2 := by
          rw [mul_pow, hr2]
          ring
        rw [e1, e2, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity), mul_pow, hr2]
        have hNaK : (N : ℝ) * a ≤ K := by
          rw [hNpq, ← hDa]
          exact hDK
        have h8 := mul_le_mul_of_nonneg_right hNaK
          (show 0 ≤ a * (p ^ 2 + q ^ 2) by positivity)
        linarith

/-- **One fast oscillator.** If a single oscillator is faster than the other `N - 1` by
`D ≥ 0`, the population locks if and only if `D ≤ K`. -/
theorem locks_fast (hN : 2 ≤ N) {K : ℝ} (hK : 0 < K) (i₀ : Fin N) (c : ℝ) {D : ℝ}
    (hD : 0 ≤ D) : Locks K (twoCluster {i₀} c D) ↔ D ≤ K := by
  refine locks_twoCluster (by omega) hK {i₀} (singleton_nonempty i₀) (fun h => ?_) c hD
  have h1 := congrArg Finset.card h
  rw [card_singleton, card_univ, Fintype.card_fin] at h1
  omega

/-! ### Three equally spaced oscillators -/

/-- The optimal scale for three equally spaced oscillators: `x₃ = √((15 - √33) / 6)`. -/
noncomputable def x3 : ℝ := √((15 - √33) / 6)

/-- The locking constant for three equally spaced oscillators. -/
noncomputable def kappa3 : ℝ := 3 * x3 * (2 - x3 ^ 2)

theorem sqrt33_bounds : (57 / 10 : ℝ) < √33 ∧ √33 < 58 / 10 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem x3_sq : x3 ^ 2 = (15 - √33) / 6 := by
  have h := sqrt33_bounds
  rw [x3, Real.sq_sqrt (by linarith)]

theorem x3_quartic : 3 * x3 ^ 4 - 15 * x3 ^ 2 + 16 = 0 := by
  have h33 : (√33 : ℝ) ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have h : x3 ^ 4 = (x3 ^ 2) ^ 2 := by ring
  rw [h, x3_sq]
  linear_combination h33 / 12

theorem x3_bounds : 1 < x3 ∧ 4 / 3 < x3 ^ 2 ∧ x3 ^ 2 < 2 := by
  have h := sqrt33_bounds
  have hsq := x3_sq
  refine ⟨?_, by rw [hsq]; linarith, by rw [hsq]; linarith⟩
  have h1 : (1 : ℝ) ^ 2 < x3 ^ 2 := by
    rw [hsq]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) h1

theorem kappa3_pos : 0 < kappa3 := by
  obtain ⟨h1, -, h3⟩ := x3_bounds
  rw [kappa3]
  have : 0 < 2 - x3 ^ 2 := by linarith
  positivity

/-- `κ₃² = (69 - 11 √33) / 2`. -/
theorem kappa3_sq : kappa3 ^ 2 = (69 - 11 * √33) / 2 := by
  have h33 : (√33 : ℝ) ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have h : kappa3 ^ 2 = 9 * x3 ^ 2 * (2 - x3 ^ 2) ^ 2 := by
    rw [kappa3]
    ring
  rw [h, x3_sq]
  linear_combination (7 / 8 - √33 / 24) * h33

/-- `κ₃ = √((69 - 11 √33) / 2) ≈ 1.70438`. -/
theorem kappa3_eq : kappa3 = √((69 - 11 * √33) / 2) := by
  rw [← kappa3_sq, Real.sqrt_sq kappa3_pos.le]

theorem kappa3_bounds : (17 / 10 : ℝ) < kappa3 ∧ kappa3 < 171 / 100 := by
  have h := sqrt33_bounds
  have h33 : (√33 : ℝ) ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hsq := kappa3_sq
  have hpos := kappa3_pos
  -- sharper bounds on √33
  have hlo : (5744 / 1000 : ℝ) < √33 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : (√33 : ℝ) < 5745 / 1000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor
  · refine lt_of_pow_lt_pow_left₀ 2 hpos.le ?_
    rw [hsq]
    linarith
  · refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [hsq]
    linarith

/-- The inequality behind the threshold: `κ₃ Δ (u + 2y) ≤ 3u²` whenever `y² = u² - Δ²`. -/
theorem three_key {u Δ y : ℝ} (hu : 0 < u) (hΔ : 0 < Δ) (hΔu : Δ ≤ u)
    (hy : y ^ 2 = u ^ 2 - Δ ^ 2) : kappa3 * Δ * (u + 2 * y) ≤ 3 * u ^ 2 := by
  obtain ⟨hx1, hx2, hx3⟩ := x3_bounds
  have hq := x3_quartic
  obtain ⟨hk1, hk2⟩ := kappa3_bounds
  have hk0 := kappa3_pos
  -- it suffices to compare squares of 2 κ Δ y and 3u² - κ Δ u
  have hrhs : 0 ≤ 3 * u ^ 2 - kappa3 * Δ * u := by nlinarith [mul_pos hu hΔ, mul_pos hu hu]
  have hfac : 9 * u ^ 4 - 6 * kappa3 * Δ * u ^ 3 - 3 * kappa3 ^ 2 * Δ ^ 2 * u ^ 2
      + 4 * kappa3 ^ 2 * Δ ^ 4
      = (u - x3 * Δ) ^ 2 * (9 * u ^ 2 + 18 * x3 * (x3 ^ 2 - 1) * Δ * u
        + (36 * x3 ^ 2 - 48) * Δ ^ 2) := by
    rw [kappa3]
    linear_combination (-3 * Δ ^ 2 * (-4 * Δ ^ 2 * x3 ^ 2 + 2 * Δ * x3 * u
      + 3 * x3 ^ 2 * u ^ 2 - u ^ 2)) * hq
  have hpos : 0 ≤ 9 * u ^ 4 - 6 * kappa3 * Δ * u ^ 3 - 3 * kappa3 ^ 2 * Δ ^ 2 * u ^ 2
      + 4 * kappa3 ^ 2 * Δ ^ 4 := by
    rw [hfac]
    have h1 : 0 < 18 * x3 * (x3 ^ 2 - 1) * Δ * u := by
      have : 0 < x3 ^ 2 - 1 := by linarith
      positivity
    have h2 : 0 < (36 * x3 ^ 2 - 48) * Δ ^ 2 := by
      have : 0 < 36 * x3 ^ 2 - 48 := by linarith
      positivity
    have h3 : 0 ≤ 9 * u ^ 2 := by positivity
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have hsq : (2 * kappa3 * Δ * y) ^ 2 ≤ (3 * u ^ 2 - kappa3 * Δ * u) ^ 2 := by
    have e : (3 * u ^ 2 - kappa3 * Δ * u) ^ 2 - (2 * kappa3 * Δ * y) ^ 2
        = 9 * u ^ 4 - 6 * kappa3 * Δ * u ^ 3 - 3 * kappa3 ^ 2 * Δ ^ 2 * u ^ 2
          + 4 * kappa3 ^ 2 * Δ ^ 4 := by
      have : (2 * kappa3 * Δ * y) ^ 2 = 4 * kappa3 ^ 2 * Δ ^ 2 * y ^ 2 := by ring
      rw [this, hy]
      ring
    linarith
  have h := (abs_le_of_sq_le_sq' hsq hrhs).2
  linarith

/-- The value of the optimum: with `u = x₃ Δ`, equality holds in `three_key`. -/
theorem three_opt {Δ : ℝ} (hΔ : 0 < Δ) :
    3 * (x3 * Δ) ^ 2 = kappa3 * Δ * (x3 * Δ + 2 * √((x3 * Δ) ^ 2 - Δ ^ 2)) := by
  obtain ⟨hx1, hx2, hx3⟩ := x3_bounds
  have hq := x3_quartic
  have hx0 : 0 < x3 := by linarith
  have hy0 : 0 ≤ Δ * (4 - 2 * x3 ^ 2) / x3 := by
    have : 0 < 4 - 2 * x3 ^ 2 := by linarith
    positivity
  have e : (x3 * Δ) ^ 2 - Δ ^ 2 = (Δ * (4 - 2 * x3 ^ 2) / x3) ^ 2 := by
    field_simp
    linear_combination (-1 : ℝ) * hq
  rw [e, Real.sqrt_sq hy0, kappa3]
  field_simp
  linear_combination (-1 : ℝ) * hq

theorem dev_three (c Δ : ℝ) :
    dev ![c + Δ, c, c - Δ] 0 = Δ ∧ dev ![c + Δ, c, c - Δ] 1 = 0
      ∧ dev ![c + Δ, c, c - Δ] 2 = -Δ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [dev, mean, Fin.sum_univ_three] <;> ring

/-- **Three equally spaced oscillators.** With natural frequencies `c + Δ`, `c`, `c - Δ`,
`Δ ≥ 0`, a phase-locked state exists if and only if `√((69 - 11 √33) / 2) Δ ≤ K`. -/
theorem locks_three {K : ℝ} (hK : 0 < K) (c : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Locks K ![c + Δ, c, c - Δ] ↔ √((69 - 11 * √33) / 2) * Δ ≤ K := by
  rw [← kappa3_eq]
  obtain ⟨hd0, hd1, hd2⟩ := dev_three c Δ
  have hk0 := kappa3_pos
  rw [locks_iff (by norm_num) hK]
  constructor
  · rintro ⟨u, hu0, hdu, hle⟩
    rcases hΔ.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      exact hK.le
    · rw [Fin.sum_univ_three, hd0, hd1, hd2, neg_sq, zero_pow two_ne_zero, sub_zero,
        Real.sqrt_sq hu0.le] at hle
      have hdu0 := hdu 0
      rw [hd0, abs_of_pos hpos] at hdu0
      obtain ⟨y, hy⟩ : ∃ y, y = √(u ^ 2 - Δ ^ 2) := ⟨_, rfl⟩
      have hy0 : 0 ≤ y := by
        rw [hy]
        exact Real.sqrt_nonneg _
      have hy2 : y ^ 2 = u ^ 2 - Δ ^ 2 := by
        rw [hy, Real.sq_sqrt (by nlinarith)]
      rw [← hy] at hle
      push_cast at hle
      have hkey := three_key hu0 hpos hdu0 hy2
      have hsum : 0 < u + 2 * y := by linarith
      by_contra hcon
      have hlt : K < kappa3 * Δ := not_le.mp hcon
      nlinarith [mul_lt_mul_of_pos_right hlt hsum]
  · intro hK'
    rcases hΔ.eq_or_lt with h0 | hpos
    · have hdev : ∀ i, dev ![c + Δ, c, c - Δ] i = 0 := by
        intro i
        fin_cases i
        · change dev ![c + Δ, c, c - Δ] 0 = 0
          rw [hd0, ← h0]
        · exact hd1
        · change dev ![c + Δ, c, c - Δ] 2 = 0
          rw [hd2, ← h0, neg_zero]
      refine ⟨K, hK, fun i => ?_, ?_⟩
      · rw [hdev i, abs_zero]
        exact hK.le
      · have hsq : √(K ^ 2 - (0 : ℝ) ^ 2) = K := by
          rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hK.le]
        simp only [hdev, hsq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact le_of_eq (by ring)
    · obtain ⟨hx1, -, -⟩ := x3_bounds
      have hu0 : 0 < x3 * Δ := by positivity
      have hΔu : Δ ≤ x3 * Δ := by nlinarith
      refine ⟨x3 * Δ, hu0, fun i => ?_, ?_⟩
      · fin_cases i
        · change |dev ![c + Δ, c, c - Δ] 0| ≤ _
          rw [hd0, abs_of_pos hpos]
          exact hΔu
        · change |dev ![c + Δ, c, c - Δ] 1| ≤ _
          rw [hd1, abs_zero]
          exact hu0.le
        · change |dev ![c + Δ, c, c - Δ] 2| ≤ _
          rw [hd2, abs_neg, abs_of_pos hpos]
          exact hΔu
      · rw [Fin.sum_univ_three, hd0, hd1, hd2, neg_sq, zero_pow two_ne_zero, sub_zero,
          Real.sqrt_sq hu0.le]
        have hopt := three_opt hpos
        have hs0 : 0 ≤ √((x3 * Δ) ^ 2 - Δ ^ 2) := Real.sqrt_nonneg _
        have hsum : 0 ≤ x3 * Δ + 2 * √((x3 * Δ) ^ 2 - Δ ^ 2) := by linarith
        have h1 := mul_le_mul_of_nonneg_right hK' hsum
        push_cast
        linarith

/-- **Sharp lower bound for three oscillators.** If `K` locks three frequencies, then
`K ≥ κ₃ (ω_i - ω_j) / 2` for every pair. By `locks_three` equality holds for equal spacing, so
among three oscillators with a given spread the equally spaced ones lock most easily. -/
theorem three_lower {K : ℝ} (hK : 0 < K) {ω : Fin 3 → ℝ} (h : Locks K ω) {i j : Fin 3}
    (hij : i ≠ j) : kappa3 * ((ω i - ω j) / 2) ≤ K := by
  obtain ⟨u, hu0, hδu, hle⟩ := centred_bound (by norm_num) hK h hij
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (ω i - ω j) / 2 := ⟨_, rfl⟩
  rw [← hδ] at hδu hle ⊢
  have hk0 := kappa3_pos
  rcases le_or_gt δ 0 with hneg | hpos
  · have h1 := mul_nonpos_of_nonneg_of_nonpos hk0.le hneg
    linarith
  · obtain ⟨hδ1, hδ2⟩ := abs_le.mp hδu
    obtain ⟨R, hR⟩ : ∃ R, R = √(u ^ 2 - δ ^ 2) := ⟨_, rfl⟩
    have hR0 : 0 ≤ R := hR ▸ Real.sqrt_nonneg _
    have hR2 : R ^ 2 = u ^ 2 - δ ^ 2 := by rw [hR, Real.sq_sqrt (by nlinarith)]
    rw [← hR] at hle
    have hkey := three_key hu0 hpos hδ2 hR2
    have hsum : 0 < u + 2 * R := by linarith
    norm_num at hle
    by_contra hcon
    have hlt : K < kappa3 * δ := not_le.mp hcon
    nlinarith [mul_lt_mul_of_pos_right hlt hsum]

/-! ### Four equally spaced oscillators -/

/-- The locking constant for four equally spaced oscillators, `≈ 2.37533`. -/
noncomputable def kappa4 : ℝ := √((595 + 73 * √73) / 216)

theorem sqrt73_bounds : (854 / 100 : ℝ) < √73 ∧ √73 < 855 / 100 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem kappa4_sq : kappa4 ^ 2 = (595 + 73 * √73) / 216 := by
  rw [kappa4, Real.sq_sqrt (by positivity)]

theorem kappa4_pos : 0 < kappa4 := Real.sqrt_pos.mpr (by positivity)

theorem kappa4_bounds : (237 / 100 : ℝ) < kappa4 ∧ kappa4 < 238 / 100 := by
  obtain ⟨hlo, hhi⟩ := sqrt73_bounds
  have hsq := kappa4_sq
  constructor
  · refine lt_of_pow_lt_pow_left₀ 2 kappa4_pos.le ?_
    rw [hsq]
    linarith
  · refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [hsq]
    linarith

/-- The gap polynomial is a perfect square times a quadratic. -/
theorem four_factor (T Δ : ℝ) :
    16 * T ^ 4 - 16 * kappa4 ^ 2 * Δ ^ 2 * T ^ 3 + 20 * kappa4 ^ 2 * Δ ^ 4 * T ^ 2
        + 4 * (kappa4 ^ 2) ^ 2 * Δ ^ 8
      = (T - (10 + √73) / 6 * Δ ^ 2) ^ 2
        * (16 * T ^ 2 + (250 - 2 * √73) / 27 * Δ ^ 2 * T + (1177 + 115 * √73) / 162 * Δ ^ 4) := by
  have hs : (√73 : ℝ) ^ 2 = 73 := Real.sq_sqrt (by norm_num)
  rw [kappa4_sq]
  linear_combination (-(Δ ^ 4 * (230 * Δ ^ 4 * √73 + 1625 * Δ ^ 4 - 24 * Δ ^ 2 * T * √73
    - 240 * Δ ^ 2 * T + 5472 * T ^ 2)) / 11664) * hs

/-- The inequality behind the threshold: `κ₄ Δ (P + Q) ≤ 2T` whenever `P² = T - 9Δ²/4` and
`Q² = T - Δ²/4`. -/
theorem four_key {T Δ P Q : ℝ} (hΔ : 0 < Δ)
    (hP2 : P ^ 2 = T - 9 / 4 * Δ ^ 2) (hQ2 : Q ^ 2 = T - 1 / 4 * Δ ^ 2) :
    kappa4 * Δ * (P + Q) ≤ 2 * T := by
  obtain ⟨hs1, hs2⟩ := sqrt73_bounds
  obtain ⟨hk1, hk2⟩ := kappa4_bounds
  have hk0 := kappa4_pos
  have hT : 0 < T := by nlinarith [sq_nonneg P, mul_pos hΔ hΔ]
  obtain ⟨k, hk⟩ : ∃ k, k = kappa4 ^ 2 := ⟨_, rfl⟩
  have hkpos : 0 < k := by
    rw [hk]
    positivity
  have hk10 : k < 10 := by
    rw [hk]
    nlinarith
  obtain ⟨M, hM⟩ : ∃ M, M = 4 * T ^ 2 - k * Δ ^ 2 * (2 * T - 5 / 2 * Δ ^ 2) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    have e : M = 4 * (T - k * Δ ^ 2 / 4) ^ 2 + k * Δ ^ 4 * (5 / 2 - k / 4) := by
      rw [hM]
      ring
    have h1 : 0 < 5 / 2 - k / 4 := by linarith
    have h2 : 0 ≤ k * Δ ^ 4 * (5 / 2 - k / 4) := by positivity
    rw [e]
    nlinarith [sq_nonneg (T - k * Δ ^ 2 / 4)]
  have hfac := four_factor T Δ
  rw [← hk] at hfac
  have hquad : 0 ≤ 16 * T ^ 2 + (250 - 2 * √73) / 27 * Δ ^ 2 * T
      + (1177 + 115 * √73) / 162 * Δ ^ 4 := by
    have h1 : 0 < (250 - 2 * √73) / 27 := by linarith
    positivity
  have hE : (2 * k * Δ ^ 2 * (P * Q)) ^ 2 ≤ M ^ 2 := by
    have e : M ^ 2 - (2 * k * Δ ^ 2 * (P * Q)) ^ 2
        = 16 * T ^ 4 - 16 * k * Δ ^ 2 * T ^ 3 + 20 * k * Δ ^ 4 * T ^ 2 + 4 * k ^ 2 * Δ ^ 8 := by
      have h : (2 * k * Δ ^ 2 * (P * Q)) ^ 2 = 4 * k ^ 2 * Δ ^ 4 * (P ^ 2 * Q ^ 2) := by ring
      rw [h, hP2, hQ2, hM]
      ring
    have h := mul_nonneg (sq_nonneg (T - (10 + √73) / 6 * Δ ^ 2)) hquad
    rw [← hfac] at h
    linarith
  have hPQ : 2 * k * Δ ^ 2 * (P * Q) ≤ M := (abs_le_of_sq_le_sq' hE hM0).2
  have hsq : (kappa4 * Δ * (P + Q)) ^ 2 ≤ (2 * T) ^ 2 := by
    have e : (kappa4 * Δ * (P + Q)) ^ 2
        = k * Δ ^ 2 * (P ^ 2 + Q ^ 2) + 2 * k * Δ ^ 2 * (P * Q) := by
      rw [hk]
      ring
    rw [e, hP2, hQ2]
    rw [hM] at hPQ
    linarith
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- At `T = (10 + √73)/6 · Δ²` the inequality of `four_key` is an equality; this is the half
that is needed. -/
theorem four_opt {T Δ P Q : ℝ} (hΔ : 0 < Δ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hP2 : P ^ 2 = T - 9 / 4 * Δ ^ 2) (hQ2 : Q ^ 2 = T - 1 / 4 * Δ ^ 2)
    (hT : T = (10 + √73) / 6 * Δ ^ 2) : 2 * T ≤ kappa4 * Δ * (P + Q) := by
  have hk0 := kappa4_pos
  obtain ⟨k, hk⟩ : ∃ k, k = kappa4 ^ 2 := ⟨_, rfl⟩
  have hkpos : 0 < k := by
    rw [hk]
    positivity
  obtain ⟨M, hM⟩ : ∃ M, M = 4 * T ^ 2 - k * Δ ^ 2 * (2 * T - 5 / 2 * Δ ^ 2) := ⟨_, rfl⟩
  have hfac := four_factor T Δ
  rw [← hk] at hfac
  have hzero : T - (10 + √73) / 6 * Δ ^ 2 = 0 := by
    rw [hT]
    ring
  rw [hzero, zero_pow two_ne_zero, zero_mul] at hfac
  have hE : M ^ 2 ≤ (2 * k * Δ ^ 2 * (P * Q)) ^ 2 := by
    have e : M ^ 2 - (2 * k * Δ ^ 2 * (P * Q)) ^ 2
        = 16 * T ^ 4 - 16 * k * Δ ^ 2 * T ^ 3 + 20 * k * Δ ^ 4 * T ^ 2 + 4 * k ^ 2 * Δ ^ 8 := by
      have h : (2 * k * Δ ^ 2 * (P * Q)) ^ 2 = 4 * k ^ 2 * Δ ^ 4 * (P ^ 2 * Q ^ 2) := by ring
      rw [h, hP2, hQ2, hM]
      ring
    linarith
  have hMle : M ≤ 2 * k * Δ ^ 2 * (P * Q) := (abs_le_of_sq_le_sq' hE (by positivity)).2
  have hsq : (2 * T) ^ 2 ≤ (kappa4 * Δ * (P + Q)) ^ 2 := by
    have e : (kappa4 * Δ * (P + Q)) ^ 2
        = k * Δ ^ 2 * (P ^ 2 + Q ^ 2) + 2 * k * Δ ^ 2 * (P * Q) := by
      rw [hk]
      ring
    rw [e, hP2, hQ2]
    rw [hM] at hMle
    linarith
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

theorem dev_four (c Δ : ℝ) :
    dev ![c + 3 * Δ / 2, c + Δ / 2, c - Δ / 2, c - 3 * Δ / 2] 0 = 3 * Δ / 2
      ∧ dev ![c + 3 * Δ / 2, c + Δ / 2, c - Δ / 2, c - 3 * Δ / 2] 1 = Δ / 2
      ∧ dev ![c + 3 * Δ / 2, c + Δ / 2, c - Δ / 2, c - 3 * Δ / 2] 2 = -(Δ / 2)
      ∧ dev ![c + 3 * Δ / 2, c + Δ / 2, c - Δ / 2, c - 3 * Δ / 2] 3 = -(3 * Δ / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [dev, mean, Fin.sum_univ_four] <;> ring

/-- **Four equally spaced oscillators.** With natural frequencies `c ± Δ/2`, `c ± 3Δ/2`,
`Δ ≥ 0`, a phase-locked state exists if and only if `√((595 + 73 √73) / 216) Δ ≤ K`. -/
theorem locks_four {K : ℝ} (hK : 0 < K) (c : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Locks K ![c + 3 * Δ / 2, c + Δ / 2, c - Δ / 2, c - 3 * Δ / 2]
      ↔ √((595 + 73 * √73) / 216) * Δ ≤ K := by
  change _ ↔ kappa4 * Δ ≤ K
  obtain ⟨hd0, hd1, hd2, hd3⟩ := dev_four c Δ
  have hk0 := kappa4_pos
  obtain ⟨hs1, hs2⟩ := sqrt73_bounds
  rw [locks_iff (by norm_num) hK]
  constructor
  · rintro ⟨u, hu0, hdu, hle⟩
    rcases hΔ.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      exact hK.le
    · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3, neg_sq, neg_sq] at hle
      have hdu0 := hdu 0
      rw [hd0, abs_of_pos (by positivity)] at hdu0
      obtain ⟨P, hP⟩ : ∃ P, P = √(u ^ 2 - (3 * Δ / 2) ^ 2) := ⟨_, rfl⟩
      obtain ⟨Q, hQ⟩ : ∃ Q, Q = √(u ^ 2 - (Δ / 2) ^ 2) := ⟨_, rfl⟩
      have hP0 : 0 ≤ P := hP ▸ Real.sqrt_nonneg _
      have hQ0 : 0 ≤ Q := hQ ▸ Real.sqrt_nonneg _
      have hP2 : P ^ 2 = u ^ 2 - 9 / 4 * Δ ^ 2 := by
        rw [hP, Real.sq_sqrt (by nlinarith)]
        ring
      have hQ2 : Q ^ 2 = u ^ 2 - 1 / 4 * Δ ^ 2 := by
        rw [hQ, Real.sq_sqrt (by nlinarith)]
        ring
      rw [← hP, ← hQ] at hle
      push_cast at hle
      have hkey := four_key hpos hP2 hQ2
      have hQpos : 0 < Q := by
        have h1 : 0 < Q ^ 2 := by nlinarith
        exact lt_of_le_of_ne hQ0 fun h => by
          rw [← h] at h1
          norm_num at h1
      have hsum : 0 < P + Q := by linarith
      by_contra hcon
      have hlt : K < kappa4 * Δ := not_le.mp hcon
      nlinarith [mul_lt_mul_of_pos_right hlt hsum]
  · intro hK'
    rcases hΔ.eq_or_lt with h0 | hpos
    · have hdev : ∀ i, dev ![c + 3 * Δ / 2, c + Δ / 2, c - Δ / 2, c - 3 * Δ / 2] i = 0 := by
        intro i
        fin_cases i
        · change dev ![c + 3 * Δ / 2, c + Δ / 2, c - Δ / 2, c - 3 * Δ / 2] 0 = 0
          rw [hd0, ← h0]
          ring
        · change dev ![c + 3 * Δ / 2, c + Δ / 2, c - Δ / 2, c - 3 * Δ / 2] 1 = 0
          rw [hd1, ← h0]
          ring
        · change dev ![c + 3 * Δ / 2, c + Δ / 2, c - Δ / 2, c - 3 * Δ / 2] 2 = 0
          rw [hd2, ← h0]
          ring
        · change dev ![c + 3 * Δ / 2, c + Δ / 2, c - Δ / 2, c - 3 * Δ / 2] 3 = 0
          rw [hd3, ← h0]
          ring
      refine ⟨K, hK, fun i => ?_, ?_⟩
      · rw [hdev i, abs_zero]
        exact hK.le
      · have hsq : √(K ^ 2 - (0 : ℝ) ^ 2) = K := by
          rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hK.le]
        simp only [hdev, hsq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact le_of_eq (by ring)
    · obtain ⟨T, hT⟩ : ∃ T, T = (10 + √73) / 6 * Δ ^ 2 := ⟨_, rfl⟩
      have hTpos : 0 < T := by
        rw [hT]
        positivity
      have hT94 : 9 / 4 * Δ ^ 2 < T := by
        rw [hT]
        nlinarith [mul_pos hpos hpos]
      obtain ⟨u, hu⟩ : ∃ u, u = √T := ⟨_, rfl⟩
      have hu0 : 0 < u := by
        rw [hu]
        exact Real.sqrt_pos.mpr hTpos
      have hu2 : u ^ 2 = T := by rw [hu, Real.sq_sqrt hTpos.le]
      have h32 : 3 * Δ / 2 ≤ u :=
        (abs_le_of_sq_le_sq' (by nlinarith : (3 * Δ / 2) ^ 2 ≤ u ^ 2) hu0.le).2
      refine ⟨u, hu0, fun i => ?_, ?_⟩
      · fin_cases i
        · change |dev ![c + 3 * Δ / 2, c + Δ / 2, c - Δ / 2, c - 3 * Δ / 2] 0| ≤ _
          rw [hd0, abs_of_pos (by positivity)]
          exact h32
        · change |dev ![c + 3 * Δ / 2, c + Δ / 2, c - Δ / 2, c - 3 * Δ / 2] 1| ≤ _
          rw [hd1, abs_of_pos (by positivity)]
          linarith
        · change |dev ![c + 3 * Δ / 2, c + Δ / 2, c - Δ / 2, c - 3 * Δ / 2] 2| ≤ _
          rw [hd2, abs_neg, abs_of_pos (by positivity)]
          linarith
        · change |dev ![c + 3 * Δ / 2, c + Δ / 2, c - Δ / 2, c - 3 * Δ / 2] 3| ≤ _
          rw [hd3, abs_neg, abs_of_pos (by positivity)]
          exact h32
      · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3, neg_sq, neg_sq]
        obtain ⟨P, hP⟩ : ∃ P, P = √(u ^ 2 - (3 * Δ / 2) ^ 2) := ⟨_, rfl⟩
        obtain ⟨Q, hQ⟩ : ∃ Q, Q = √(u ^ 2 - (Δ / 2) ^ 2) := ⟨_, rfl⟩
        have hP0 : 0 ≤ P := hP ▸ Real.sqrt_nonneg _
        have hQ0 : 0 ≤ Q := hQ ▸ Real.sqrt_nonneg _
        have hP2 : P ^ 2 = T - 9 / 4 * Δ ^ 2 := by
          rw [hP, Real.sq_sqrt (by nlinarith), hu2]
          ring
        have hQ2 : Q ^ 2 = T - 1 / 4 * Δ ^ 2 := by
          rw [hQ, Real.sq_sqrt (by nlinarith), hu2]
          ring
        rw [← hP, ← hQ, hu2]
        have hopt := four_opt hpos hP0 hQ0 hP2 hQ2 hT
        have hsum : 0 ≤ P + Q := by linarith
        have h1 := mul_le_mul_of_nonneg_right hK' hsum
        push_cast
        linarith

end Locking
