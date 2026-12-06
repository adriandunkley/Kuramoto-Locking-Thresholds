/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Dunkley
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.BigOperators.Field

/-!
# Phase locking in the Kuramoto model

`N` oscillators with natural frequencies `ω_i` and all-to-all coupling `K`:

`θ_i' = ω_i + (K / N) ∑_j sin (θ_j - θ_i)`.

A state is *phase-locked* when all oscillators have the same instantaneous frequency
(`IsLocked`); such a state rotates rigidly (`locked_solution`).

The main result, `locks_iff`, is the existence criterion of Aeyels–Rogge, Mirollo–Strogatz and
Verwoerd–Mason: with `d_i = ω_i - mean ω`, a locked state exists for `K > 0` if and only if

`N u² ≤ K ∑_i √(u² - d_i²)`  for some `u > 0` with `|d_i| ≤ u` for all `i`.

Two consequences hold for every set of frequencies. With `D` the largest difference between two
natural frequencies, `K ≥ D` is enough for locking (`locks_of_spread_le`), and locking forces
`N D ≤ 2 (N - 1) K` (`spread_le_of_locks`). Among all frequencies with a given spread the
easiest to lock have two outliers and everything else midway between them (`centred_bound`).
-/

@[expose] public section

open Finset Real

namespace Locking

variable {N : ℕ}

/-- The right-hand side of the Kuramoto model. -/
noncomputable def field (K : ℝ) (ω θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  ω i + K / N * ∑ j, sin (θ j - θ i)

/-- A phase-locked state: every oscillator has the same instantaneous frequency. -/
def IsLocked (K : ℝ) (ω θ : Fin N → ℝ) : Prop := ∃ Ω : ℝ, ∀ i, field K ω θ i = Ω

/-- The coupling `K` admits a phase-locked state for the frequencies `ω`. -/
def Locks (K : ℝ) (ω : Fin N → ℝ) : Prop := ∃ θ : Fin N → ℝ, IsLocked K ω θ

/-- The mean natural frequency. -/
noncomputable def mean (ω : Fin N → ℝ) : ℝ := (∑ i, ω i) / N

/-- The deviation of each natural frequency from the mean. -/
noncomputable def dev (ω : Fin N → ℝ) (i : Fin N) : ℝ := ω i - mean ω

/-- The gap function whose zeros give the locked states. -/
noncomputable def gap (K : ℝ) (ω : Fin N → ℝ) (v : ℝ) : ℝ :=
  K * ∑ i, √(v ^ 2 - dev ω i ^ 2) - N * v ^ 2

theorem sum_dev (hN : 0 < N) (ω : Fin N → ℝ) : ∑ i, dev ω i = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h : (N : ℝ) * ((∑ i, ω i) / N) = ∑ i, ω i := by field_simp
  simp only [dev, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mean]
  linarith

theorem sum_sin_sub (θ : Fin N → ℝ) (i : Fin N) :
    ∑ j, sin (θ j - θ i) = (∑ j, sin (θ j)) * cos (θ i) - (∑ j, cos (θ j)) * sin (θ i) := by
  simp only [sin_sub, sum_sub_distrib, sum_mul]

/-- The field depends on the phases only through their differences. -/
theorem field_add_const (K : ℝ) (ω θ : Fin N → ℝ) (c : ℝ) (i : Fin N) :
    field K ω (fun j => θ j + c) i = field K ω θ i := by
  simp only [field, add_sub_add_right_eq_sub]

/-- A phase-locked state rotates rigidly: `θ_i(t) = θ_i + Ω t` solves the Kuramoto model. -/
theorem locked_solution {K : ℝ} {ω θ : Fin N → ℝ} {Ω : ℝ} (h : ∀ i, field K ω θ i = Ω)
    (i : Fin N) (t : ℝ) :
    HasDerivAt (fun s => θ i + Ω * s) (field K ω (fun j => θ j + Ω * t) i) t := by
  rw [field_add_const, h i]
  simpa using ((hasDerivAt_id t).const_mul Ω).const_add (θ i)

/-- The common frequency of a locked state is the mean natural frequency. -/
theorem freq_eq_mean (hN : 0 < N) {K : ℝ} {ω θ : Fin N → ℝ} {Ω : ℝ}
    (h : ∀ i, field K ω θ i = Ω) : Ω = mean ω := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum : ∑ i, field K ω θ i = ∑ i, ω i := by
    simp only [field, sum_sin_sub, sum_add_distrib, ← mul_sum, sum_sub_distrib]
    ring
  have hconst : ∑ i : Fin N, field K ω θ i = N * Ω := by
    simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mean, ← hsum, hconst]
  field_simp

theorem continuous_gap (K : ℝ) (ω : Fin N → ℝ) : Continuous (gap K ω) := by
  unfold gap
  exact (continuous_const.mul (continuous_finsetSum _ fun i _ =>
    Real.continuous_sqrt.comp ((continuous_pow 2).sub continuous_const))).sub
    (continuous_const.mul (continuous_pow 2))

/-- **The existence criterion.** For `K > 0`, a phase-locked state exists if and only if
`N u² ≤ K ∑ √(u² - d_i²)` for some `u > 0` that dominates every `|d_i|`. -/
theorem locks_iff (hN : 0 < N) {K : ℝ} (hK : 0 < K) (ω : Fin N → ℝ) :
    Locks K ω ↔ ∃ u : ℝ, 0 < u ∧ (∀ i, |dev ω i| ≤ u) ∧
      N * u ^ 2 ≤ K * ∑ i, √(u ^ 2 - dev ω i ^ 2) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · rintro ⟨θ, Ω, hΩ⟩
    have hmean := freq_eq_mean hN hΩ
    obtain ⟨C, hC⟩ : ∃ C, C = ∑ j, cos (θ j) := ⟨_, rfl⟩
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ j, sin (θ j) := ⟨_, rfl⟩
    have hdev : ∀ i, dev ω i = K / N * (C * sin (θ i) - S * cos (θ i)) := by
      intro i
      have h := hΩ i
      rw [field, sum_sin_sub, ← hC, ← hS, hmean] at h
      rw [dev]
      linarith
    by_cases hρ : C ^ 2 + S ^ 2 = 0
    · have hC0 : C = 0 := by nlinarith [sq_nonneg C, sq_nonneg S]
      have hS0 : S = 0 := by nlinarith [sq_nonneg C, sq_nonneg S]
      have hd0 : ∀ i, dev ω i = 0 := by
        intro i
        rw [hdev i, hC0, hS0]
        ring
      refine ⟨K, hK, fun i => ?_, ?_⟩
      · rw [hd0 i, abs_zero]
        exact hK.le
      · have hsq : √(K ^ 2 - (0 : ℝ) ^ 2) = K := by
          rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hK.le]
        simp only [hd0, hsq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact le_of_eq (by ring)
    · have hρpos : 0 < C ^ 2 + S ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hρ)
      obtain ⟨ρ, hρ0, hρ2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ^ 2 = C ^ 2 + S ^ 2 :=
        ⟨√(C ^ 2 + S ^ 2), Real.sqrt_pos.mpr hρpos, Real.sq_sqrt hρpos.le⟩
      obtain ⟨u, hu⟩ : ∃ u : ℝ, u = K * ρ / N := ⟨_, rfl⟩
      have hu0 : 0 < u := by
        rw [hu]
        positivity
      have hNu : (N : ℝ) * u = K * ρ := by
        rw [hu]
        field_simp
      have hab : ∀ i, ((C * cos (θ i) + S * sin (θ i)) / ρ) ^ 2
          + ((C * sin (θ i) - S * cos (θ i)) / ρ) ^ 2 = 1 := by
        intro i
        field_simp
        linear_combination (C ^ 2 + S ^ 2) * sin_sq_add_cos_sq (θ i) - hρ2
      have hdev' : ∀ i, dev ω i = u * ((C * sin (θ i) - S * cos (θ i)) / ρ) := by
        intro i
        rw [hdev i, hu]
        field_simp
      refine ⟨u, hu0, fun i => ?_, ?_⟩
      · rw [hdev' i, abs_mul, abs_of_pos hu0]
        have hb : |(C * sin (θ i) - S * cos (θ i)) / ρ| ≤ 1 := by
          refine (sq_le_one_iff_abs_le_one _).mp ?_
          nlinarith [hab i, sq_nonneg ((C * cos (θ i) + S * sin (θ i)) / ρ)]
        exact mul_le_of_le_one_right hu0.le hb
      · have hterm : ∀ i, u * ((C * cos (θ i) + S * sin (θ i)) / ρ)
            ≤ √(u ^ 2 - dev ω i ^ 2) := by
          intro i
          have e : u ^ 2 - dev ω i ^ 2 = (u * ((C * cos (θ i) + S * sin (θ i)) / ρ)) ^ 2 := by
            rw [hdev' i]
            linear_combination (-(u ^ 2)) * hab i
          rw [e, Real.sqrt_sq_eq_abs]
          exact le_abs_self _
        have hsum : ∑ i, u * ((C * cos (θ i) + S * sin (θ i)) / ρ) = u * ρ := by
          rw [← mul_sum, ← Finset.sum_div, sum_add_distrib, ← mul_sum, ← mul_sum, ← hC, ← hS,
            show C * C + S * S = ρ ^ 2 by rw [hρ2]; ring]
          field_simp
        calc (N : ℝ) * u ^ 2 = K * (u * ρ) := by
              rw [pow_two, ← mul_assoc, hNu]
              ring
          _ = K * ∑ i, u * ((C * cos (θ i) + S * sin (θ i)) / ρ) := by rw [hsum]
          _ ≤ K * ∑ i, √(u ^ 2 - dev ω i ^ 2) :=
              mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hterm i) hK.le
  · rintro ⟨u, hu0, hdu, hle⟩
    have hGu : 0 ≤ gap K ω u := by
      rw [gap]
      linarith
    have hv1 : u ≤ max u K := le_max_left _ _
    have hvK : K ≤ max u K := le_max_right _ _
    have hm0 : 0 < max u K := lt_of_lt_of_le hu0 hv1
    have hGv : gap K ω (max u K) ≤ 0 := by
      have hsq : ∀ i, √((max u K) ^ 2 - dev ω i ^ 2) ≤ max u K := by
        intro i
        calc √((max u K) ^ 2 - dev ω i ^ 2) ≤ √((max u K) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (dev ω i)])
          _ = max u K := Real.sqrt_sq hm0.le
      have hsum : ∑ i, √((max u K) ^ 2 - dev ω i ^ 2) ≤ N * max u K := by
        calc ∑ i, √((max u K) ^ 2 - dev ω i ^ 2) ≤ ∑ _i : Fin N, max u K :=
              sum_le_sum fun i _ => hsq i
          _ = N * max u K := by simp
      have h1 := mul_le_mul_of_nonneg_left hsum hK.le
      have h2 := mul_le_mul_of_nonneg_left hvK (mul_nonneg hNpos.le hm0.le)
      rw [gap]
      nlinarith
    obtain ⟨v, ⟨hv_lo, -⟩, hGv0⟩ :=
      intermediate_value_Icc' hv1 (continuous_gap K ω).continuousOn ⟨hGv, hGu⟩
    have hv0 : 0 < v := lt_of_lt_of_le hu0 hv_lo
    have hKsum : K * ∑ i, √(v ^ 2 - dev ω i ^ 2) = N * v ^ 2 := by
      rw [gap] at hGv0
      linarith
    have hratio : ∀ i, -1 ≤ dev ω i / v ∧ dev ω i / v ≤ 1 := by
      intro i
      have h := abs_le.mp ((hdu i).trans hv_lo)
      constructor
      · rw [le_div_iff₀ hv0]
        linarith
      · rw [div_le_iff₀ hv0]
        linarith
    have hsin : ∀ j, sin (arcsin (dev ω j / v)) = dev ω j / v :=
      fun j => sin_arcsin (hratio j).1 (hratio j).2
    have hcos : ∀ j, cos (arcsin (dev ω j / v)) = √(v ^ 2 - dev ω j ^ 2) / v := by
      intro j
      have e : v ^ 2 - dev ω j ^ 2 = v ^ 2 * (1 - (dev ω j / v) ^ 2) := by field_simp
      rw [cos_arcsin, e, Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv0.le]
      field_simp
    have hS : ∑ j, sin (arcsin (dev ω j / v)) = 0 := by
      simp only [hsin]
      rw [← Finset.sum_div, sum_dev hN, zero_div]
    have hC : ∑ j, cos (arcsin (dev ω j / v)) = N * v / K := by
      simp only [hcos]
      rw [← Finset.sum_div, div_eq_div_iff hv0.ne' hK.ne']
      linear_combination hKsum
    refine ⟨fun i => arcsin (dev ω i / v), mean ω, fun i => ?_⟩
    change ω i + K / N * ∑ j, sin (arcsin (dev ω j / v) - arcsin (dev ω i / v)) = mean ω
    rw [sum_sin_sub, hS, hC, hsin i]
    have e : K / N * (0 * cos (arcsin (dev ω i / v)) - N * v / K * (dev ω i / v))
        = -(dev ω i) := by
      field_simp
      ring
    rw [e, dev]
    ring

/-- More coupling never destroys locking. -/
theorem Locks.mono (hN : 0 < N) {K K' : ℝ} (hK : 0 < K) (hKK' : K ≤ K') {ω : Fin N → ℝ}
    (h : Locks K ω) : Locks K' ω := by
  obtain ⟨u, hu0, hdu, hle⟩ := (locks_iff hN hK ω).mp h
  refine (locks_iff hN (lt_of_lt_of_le hK hKK') ω).mpr ⟨u, hu0, hdu, hle.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hKK' (sum_nonneg fun i _ => Real.sqrt_nonneg _)

/-- **Lower bound.** Locking needs `K ≥ max_i |ω_i - mean ω|`. -/
theorem abs_dev_le_of_locks (hN : 0 < N) {K : ℝ} (hK : 0 < K) {ω : Fin N → ℝ}
    (h : Locks K ω) (i : Fin N) : |dev ω i| ≤ K := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨u, hu0, hdu, hle⟩ := (locks_iff hN hK ω).mp h
  have hsq : ∀ j, √(u ^ 2 - dev ω j ^ 2) ≤ u := by
    intro j
    calc √(u ^ 2 - dev ω j ^ 2) ≤ √(u ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (dev ω j)])
      _ = u := Real.sqrt_sq hu0.le
  have hsum : ∑ j, √(u ^ 2 - dev ω j ^ 2) ≤ N * u := by
    calc ∑ j, √(u ^ 2 - dev ω j ^ 2) ≤ ∑ _j : Fin N, u := sum_le_sum fun j _ => hsq j
      _ = N * u := by simp
  have h1 := mul_le_mul_of_nonneg_left hsum hK.le
  have huK : u ≤ K := by
    by_contra hcon
    have hlt : K < u := not_le.mp hcon
    have h2 : K * (N * u) < u * (N * u) := mul_lt_mul_of_pos_right hlt (by positivity)
    nlinarith
  exact (hdu i).trans huK

/-- **Upper bound.** `K ≥ 2 max_i |ω_i - mean ω|` is always enough. -/
theorem locks_of_two_mul_le (hN : 0 < N) {K m : ℝ} (hK : 0 < K) {ω : Fin N → ℝ}
    (hm : ∀ i, |dev ω i| ≤ m) (h2 : 2 * m ≤ K) : Locks K ω := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm ⟨0, hN⟩)
  rw [locks_iff hN hK]
  rcases hm0.eq_or_lt with h0 | hpos
  · have hd0 : ∀ i, dev ω i = 0 := fun i => abs_eq_zero.mp (le_antisymm (h0 ▸ hm i) (abs_nonneg _))
    refine ⟨K, hK, fun i => ?_, ?_⟩
    · rw [hd0 i, abs_zero]
      exact hK.le
    · have hsq : √(K ^ 2 - (0 : ℝ) ^ 2) = K := by
        rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hK.le]
      simp only [hd0, hsq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring)
  · have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
    have h2sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt two_pos.le
    have h21 : (1 : ℝ) ≤ √2 := (Real.le_sqrt' one_pos).mpr (by norm_num)
    refine ⟨√2 * m, by positivity, fun i => ?_, ?_⟩
    · exact (hm i).trans (by nlinarith)
    · have hterm : ∀ i, m ≤ √((√2 * m) ^ 2 - dev ω i ^ 2) := by
        intro i
        refine (Real.le_sqrt' hpos).mpr ?_
        have hd : dev ω i ^ 2 ≤ m ^ 2 := by
          have h := abs_le.mp (hm i)
          nlinarith
        rw [mul_pow, h2sq]
        linarith
      have hsum : (N : ℝ) * m ≤ ∑ i, √((√2 * m) ^ 2 - dev ω i ^ 2) := by
        calc (N : ℝ) * m = ∑ _i : Fin N, m := by simp
          _ ≤ ∑ i, √((√2 * m) ^ 2 - dev ω i ^ 2) := sum_le_sum fun i _ => hterm i
      have h1 := mul_le_mul_of_nonneg_left hsum hK.le
      have e : (√2 * m) ^ 2 = 2 * m ^ 2 := by rw [mul_pow, h2sq]
      have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hNpos.le hpos.le)
      calc (N : ℝ) * (√2 * m) ^ 2 = 2 * m * (N * m) := by
            rw [e]
            ring
        _ ≤ K * (N * m) := h3
        _ ≤ K * ∑ i, √((√2 * m) ^ 2 - dev ω i ^ 2) := h1

/-- **The spread is enough.** If no two natural frequencies differ by more than `K`, a locked
state exists. This is the existence part of the sufficient condition of Chopra–Spong and
Dörfler–Bullo, obtained here from `locks_iff` by a chord bound on the concave square root. -/
theorem locks_of_spread_le (hN : 0 < N) {K : ℝ} (hK : 0 < K) {ω : Fin N → ℝ}
    (h : ∀ i j, ω i - ω j ≤ K) : Locks K ω := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨i₁, hi₁⟩ := Finite.exists_max (dev ω)
  obtain ⟨i₂, hi₂⟩ := Finite.exists_min (dev ω)
  obtain ⟨a, ha⟩ : ∃ a, a = dev ω i₁ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = -dev ω i₂ := ⟨_, rfl⟩
  have hsum := sum_dev hN ω
  have hda : ∀ i, dev ω i ≤ a := fun i => ha ▸ hi₁ i
  have hdb : ∀ i, -b ≤ dev ω i := fun i => by
    rw [hb, neg_neg]
    exact hi₂ i
  have ha0 : 0 ≤ a := by
    by_contra hcon
    have hlt : a < 0 := not_le.mp hcon
    have h1 : ∑ i, dev ω i < 0 := by
      calc ∑ i, dev ω i ≤ ∑ _i : Fin N, a := sum_le_sum fun i _ => hda i
        _ = N * a := by simp
        _ < 0 := mul_neg_of_pos_of_neg hNpos hlt
    linarith
  have hb0 : 0 ≤ b := by
    by_contra hcon
    have hlt : b < 0 := not_le.mp hcon
    have h1 : 0 < ∑ i, dev ω i := by
      calc (0 : ℝ) < N * (-b) := mul_pos hNpos (by linarith)
        _ = ∑ _i : Fin N, (-b) := by simp
        _ ≤ ∑ i, dev ω i := sum_le_sum fun i _ => hdb i
    linarith
  have habK : a + b ≤ K := by
    have h1 := h i₁ i₂
    have e : a + b = ω i₁ - ω i₂ := by
      rw [ha, hb, dev, dev]
      ring
    linarith
  rw [locks_iff hN hK]
  rcases (add_nonneg ha0 hb0).eq_or_lt with h0 | hpos
  · have hd0 : ∀ i, dev ω i = 0 := fun i => by
      have h1 := hda i
      have h2 := hdb i
      linarith
    refine ⟨K, hK, fun i => ?_, ?_⟩
    · rw [hd0 i, abs_zero]
      exact hK.le
    · have hsq : √(K ^ 2 - (0 : ℝ) ^ 2) = K := by
        rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hK.le]
      simp only [hd0, hsq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring)
  · obtain ⟨u, hu⟩ : ∃ u, u = √(a ^ 2 + b ^ 2) := ⟨_, rfl⟩
    have hu2 : u ^ 2 = a ^ 2 + b ^ 2 := by
      rw [hu, Real.sq_sqrt (by positivity)]
    have hu0 : 0 < u := by
      rw [hu]
      exact Real.sqrt_pos.mpr (by nlinarith [mul_pos hpos hpos, sq_nonneg (a - b)])
    have hau : a ≤ u := (abs_le_of_sq_le_sq' (by nlinarith : a ^ 2 ≤ u ^ 2) hu0.le).2
    have hbu : b ≤ u := (abs_le_of_sq_le_sq' (by nlinarith : b ^ 2 ≤ u ^ 2) hu0.le).2
    have hdu : ∀ i, |dev ω i| ≤ u := fun i =>
      abs_le.mpr ⟨by linarith [hdb i], by linarith [hda i]⟩
    -- the square root lies above its chord through `-b` and `a`
    have chord : ∀ i, (u ^ 2 + (b - a) * dev ω i) / (a + b) ≤ √(u ^ 2 - dev ω i ^ 2) := by
      intro i
      obtain ⟨d, hd⟩ : ∃ d, d = dev ω i := ⟨_, rfl⟩
      have hd1 : d ≤ a := hd ▸ hda i
      have hd2 : -b ≤ d := hd ▸ hdb i
      rw [← hd, div_le_iff₀ hpos]
      by_cases hneg : u ^ 2 + (b - a) * d ≤ 0
      · exact hneg.trans (mul_nonneg (Real.sqrt_nonneg _) hpos.le)
      · push Not at hneg
        have hrad : 0 ≤ u ^ 2 - d ^ 2 := by nlinarith
        have hs : √(u ^ 2 - d ^ 2) ^ 2 = u ^ 2 - d ^ 2 := Real.sq_sqrt hrad
        have key : (u ^ 2 - d ^ 2) * (a + b) ^ 2 - (u ^ 2 + (b - a) * d) ^ 2
            = 2 * u ^ 2 * ((a - d) * (b + d)) := by
          rw [hu2]
          ring
        have hprod : 0 ≤ 2 * u ^ 2 * ((a - d) * (b + d)) :=
          mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
        have hsq : (u ^ 2 + (b - a) * d) ^ 2 ≤ (√(u ^ 2 - d ^ 2) * (a + b)) ^ 2 := by
          rw [mul_pow, hs]
          linarith
        exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hpos.le)).2
    have hsumle : (N : ℝ) * u ^ 2 / (a + b) ≤ ∑ i, √(u ^ 2 - dev ω i ^ 2) := by
      calc (N : ℝ) * u ^ 2 / (a + b) = ∑ i, (u ^ 2 + (b - a) * dev ω i) / (a + b) := by
            rw [← Finset.sum_div, sum_add_distrib, ← mul_sum, hsum, mul_zero, add_zero,
              sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i, √(u ^ 2 - dev ω i ^ 2) := sum_le_sum fun i _ => chord i
    refine ⟨u, hu0, hdu, ?_⟩
    have h1 := mul_le_mul_of_nonneg_left hsumle hK.le
    have h2 : (N : ℝ) * u ^ 2 ≤ K * ((N : ℝ) * u ^ 2 / (a + b)) := by
      rw [← mul_div_assoc, le_div_iff₀ hpos]
      have h3 := mul_le_mul_of_nonneg_right habK (by positivity : 0 ≤ (N : ℝ) * u ^ 2)
      linarith
    exact h2.trans h1

/-- **Lower bound in terms of the spread.** Locking needs `N (ω_i - ω_j) ≤ 2 (N - 1) K` for
every pair of oscillators. -/
theorem spread_le_of_locks (hN : 2 ≤ N) {K : ℝ} (hK : 0 < K) {ω : Fin N → ℝ}
    (h : Locks K ω) (i j : Fin N) : N * (ω i - ω j) ≤ 2 * (N - 1) * K := by
  have hN0 : 0 < N := by omega
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨u, hu0, hdu, hle⟩ := (locks_iff hN0 hK ω).mp h
  rcases eq_or_ne i j with rfl | hij
  · rw [sub_self, mul_zero]
    exact mul_nonneg (mul_nonneg two_pos.le (by linarith)) hK.le
  obtain ⟨a, ha⟩ : ∃ a, a = dev ω i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = dev ω j := ⟨_, rfl⟩
  have hab : ω i - ω j = a - b := by
    rw [ha, hb, dev, dev]
    ring
  have hau := abs_le.mp (hdu i)
  rw [← ha] at hau
  have hbu := abs_le.mp (hdu j)
  rw [← hb] at hbu
  rw [hab]
  rcases le_or_gt (a - b) 0 with hs | hs
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ N - 1) hK.le,
      mul_nonneg (by linarith : (0 : ℝ) ≤ N) (by linarith : 0 ≤ b - a)]
  obtain ⟨P, hP⟩ : ∃ P, P = √(u ^ 2 - a ^ 2) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = √(u ^ 2 - b ^ 2) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hP ▸ Real.sqrt_nonneg _
  have hQ0 : 0 ≤ Q := hQ ▸ Real.sqrt_nonneg _
  have hP2 : a ^ 2 + P ^ 2 = u ^ 2 := by
    rw [hP, Real.sq_sqrt (by nlinarith)]
    ring
  have hQ2 : b ^ 2 + Q ^ 2 = u ^ 2 := by
    rw [hQ, Real.sq_sqrt (by nlinarith)]
    ring
  have hsq : ∀ k, √(u ^ 2 - dev ω k ^ 2) ≤ u := by
    intro k
    calc √(u ^ 2 - dev ω k ^ 2) ≤ √(u ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (dev ω k)])
      _ = u := Real.sqrt_sq hu0.le
  -- split the two distinguished terms off the sum
  have hsum : ∑ k, √(u ^ 2 - dev ω k ^ 2) ≤ P + Q + ((N : ℝ) - 2) * u := by
    have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
    have e1 : ∑ k, √(u ^ 2 - dev ω k ^ 2)
        = √(u ^ 2 - dev ω i ^ 2) + ∑ k ∈ univ.erase i, √(u ^ 2 - dev ω k ^ 2) :=
      (add_sum_erase univ _ (mem_univ i)).symm
    have e2 : ∑ k ∈ univ.erase i, √(u ^ 2 - dev ω k ^ 2)
        = √(u ^ 2 - dev ω j ^ 2) + ∑ k ∈ (univ.erase i).erase j, √(u ^ 2 - dev ω k ^ 2) :=
      (add_sum_erase (univ.erase i) _ hj).symm
    have hcard : ((univ.erase i).erase j).card = N - 2 := by
      rw [card_erase_of_mem hj, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      omega
    have e3 : ∑ k ∈ (univ.erase i).erase j, √(u ^ 2 - dev ω k ^ 2) ≤ ((N : ℝ) - 2) * u := by
      calc ∑ k ∈ (univ.erase i).erase j, √(u ^ 2 - dev ω k ^ 2)
          ≤ ∑ _k ∈ (univ.erase i).erase j, u := sum_le_sum fun k _ => hsq k
        _ = ((N : ℝ) - 2) * u := by
            rw [sum_const, hcard, nsmul_eq_mul, Nat.cast_sub hN]
            norm_num
    rw [e1, e2, ← ha, ← hb, ← hP, ← hQ]
    linarith
  have h1 : 2 * (a * P) ≤ u ^ 2 := by nlinarith [sq_nonneg (a - P)]
  have h2 : -(2 * (b * Q)) ≤ u ^ 2 := by nlinarith [sq_nonneg (b + Q)]
  have h3 : a * Q - b * P ≤ u ^ 2 := by
    have e : (a * Q - b * P) ^ 2
        = (a ^ 2 + P ^ 2) * (b ^ 2 + Q ^ 2) - (a * b + P * Q) ^ 2 := by ring
    have h4 : (a * Q - b * P) ^ 2 ≤ (u ^ 2) ^ 2 := by
      rw [e, hP2, hQ2]
      nlinarith [sq_nonneg (a * b + P * Q)]
    exact (abs_le_of_sq_le_sq' h4 (sq_nonneg u)).2
  have h5 : (a - b) * (P + Q) ≤ 2 * u ^ 2 := by nlinarith
  have h6 : a - b ≤ 2 * u := by linarith [hau.2, hbu.1]
  have h7 : (N : ℝ) * u ^ 2 ≤ K * (P + Q + ((N : ℝ) - 2) * u) :=
    hle.trans (mul_le_mul_of_nonneg_left hsum hK.le)
  have h8 : (N : ℝ) * u ^ 2 * (a - b) ≤ K * (2 * ((N : ℝ) - 1) * u ^ 2) := by
    calc (N : ℝ) * u ^ 2 * (a - b) ≤ K * (P + Q + ((N : ℝ) - 2) * u) * (a - b) :=
          mul_le_mul_of_nonneg_right h7 hs.le
      _ = K * ((a - b) * (P + Q) + ((N : ℝ) - 2) * u * (a - b)) := by ring
      _ ≤ K * (2 * u ^ 2 + ((N : ℝ) - 2) * u * (2 * u)) := by
          refine mul_le_mul_of_nonneg_left ?_ hK.le
          have h9 := mul_le_mul_of_nonneg_left h6
            (mul_nonneg (by linarith : (0 : ℝ) ≤ (N : ℝ) - 2) hu0.le)
          linarith
      _ = K * (2 * ((N : ℝ) - 1) * u ^ 2) := by ring
  have hu2 : 0 < u ^ 2 := by positivity
  by_contra hcon
  have hlt := not_le.mp hcon
  nlinarith [mul_lt_mul_of_pos_right hlt hu2]

/-! ### The easiest configuration with a given spread -/

/-- Concavity of the square root in the form needed here: two terms of the criterion are at
most twice the term at half their separation. -/
theorem sqrt_add_sqrt_le {u a b : ℝ} (ha : |a| ≤ u) (hb : |b| ≤ u) :
    √(u ^ 2 - a ^ 2) + √(u ^ 2 - b ^ 2) ≤ 2 * √(u ^ 2 - ((a - b) / 2) ^ 2) := by
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  obtain ⟨P, hP⟩ : ∃ P, P = √(u ^ 2 - a ^ 2) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = √(u ^ 2 - b ^ 2) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = √(u ^ 2 - ((a - b) / 2) ^ 2) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hP ▸ Real.sqrt_nonneg _
  have hQ0 : 0 ≤ Q := hQ ▸ Real.sqrt_nonneg _
  have hR0 : 0 ≤ R := hR ▸ Real.sqrt_nonneg _
  have hP2 : P ^ 2 = u ^ 2 - a ^ 2 := by rw [hP, Real.sq_sqrt (by nlinarith)]
  have hQ2 : Q ^ 2 = u ^ 2 - b ^ 2 := by rw [hQ, Real.sq_sqrt (by nlinarith)]
  have hR2 : R ^ 2 = u ^ 2 - ((a - b) / 2) ^ 2 := by rw [hR, Real.sq_sqrt (by nlinarith)]
  rw [← hP, ← hQ, ← hR]
  have hab : 0 ≤ u ^ 2 + a * b := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ u + a) (by linarith : 0 ≤ u + b),
      mul_nonneg (by linarith : 0 ≤ u - a) (by linarith : 0 ≤ u - b)]
  have hPQ : P * Q ≤ u ^ 2 + a * b := by
    have h : (P * Q) ^ 2 ≤ (u ^ 2 + a * b) ^ 2 := by
      rw [mul_pow, hP2, hQ2]
      nlinarith [mul_nonneg (sq_nonneg u) (sq_nonneg (a + b))]
    exact (abs_le_of_sq_le_sq' h hab).2
  have hsq : (P + Q) ^ 2 ≤ (2 * R) ^ 2 := by
    have e1 : (P + Q) ^ 2 = P ^ 2 + Q ^ 2 + 2 * (P * Q) := by ring
    have e2 : (2 * R) ^ 2 = 4 * R ^ 2 := by ring
    rw [e1, e2, hP2, hQ2, hR2]
    linarith
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- All but two terms of the criterion are bounded by `u`. -/
theorem sum_sqrt_le_two (hN : 2 ≤ N) {u : ℝ} (hu : 0 < u) (d : Fin N → ℝ) {i j : Fin N}
    (hij : i ≠ j) :
    ∑ k, √(u ^ 2 - d k ^ 2) ≤ √(u ^ 2 - d i ^ 2) + √(u ^ 2 - d j ^ 2) + ((N : ℝ) - 2) * u := by
  have hsq : ∀ k, √(u ^ 2 - d k ^ 2) ≤ u := by
    intro k
    calc √(u ^ 2 - d k ^ 2) ≤ √(u ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (d k)])
      _ = u := Real.sqrt_sq hu.le
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
  have e1 : ∑ k, √(u ^ 2 - d k ^ 2)
      = √(u ^ 2 - d i ^ 2) + ∑ k ∈ univ.erase i, √(u ^ 2 - d k ^ 2) :=
    (add_sum_erase univ _ (mem_univ i)).symm
  have e2 : ∑ k ∈ univ.erase i, √(u ^ 2 - d k ^ 2)
      = √(u ^ 2 - d j ^ 2) + ∑ k ∈ (univ.erase i).erase j, √(u ^ 2 - d k ^ 2) :=
    (add_sum_erase (univ.erase i) _ hj).symm
  have hcard : ((univ.erase i).erase j).card = N - 2 := by
    rw [card_erase_of_mem hj, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    omega
  have e3 : ∑ k ∈ (univ.erase i).erase j, √(u ^ 2 - d k ^ 2) ≤ ((N : ℝ) - 2) * u := by
    calc ∑ k ∈ (univ.erase i).erase j, √(u ^ 2 - d k ^ 2)
        ≤ ∑ _k ∈ (univ.erase i).erase j, u := sum_le_sum fun k _ => hsq k
      _ = ((N : ℝ) - 2) * u := by
          rw [sum_const, hcard, nsmul_eq_mul, Nat.cast_sub hN]
          norm_num
  rw [e1, e2]
  linarith

/-- **Reduction to two outliers and a centred bulk.** If `K` locks `ω`, then for any two
oscillators `i ≠ j` the criterion holds for the configuration in which those two keep their
frequency difference and the other `N - 2` sit midway between them. That configuration is
therefore the easiest to lock among all those with the same spread. -/
theorem centred_bound (hN : 2 ≤ N) {K : ℝ} (hK : 0 < K) {ω : Fin N → ℝ} (h : Locks K ω)
    {i j : Fin N} (hij : i ≠ j) :
    ∃ u : ℝ, 0 < u ∧ |(ω i - ω j) / 2| ≤ u ∧
      N * u ^ 2 ≤ K * (2 * √(u ^ 2 - ((ω i - ω j) / 2) ^ 2) + ((N : ℝ) - 2) * u) := by
  obtain ⟨u, hu0, hdu, hle⟩ := (locks_iff (by omega) hK ω).mp h
  have hab : (ω i - ω j) / 2 = (dev ω i - dev ω j) / 2 := by
    rw [dev, dev]
    ring
  obtain ⟨ha1, ha2⟩ := abs_le.mp (hdu i)
  obtain ⟨hb1, hb2⟩ := abs_le.mp (hdu j)
  refine ⟨u, hu0, ?_, ?_⟩
  · rw [hab, abs_le]
    constructor <;> linarith
  · rw [hab]
    have h1 := sum_sqrt_le_two hN hu0 (dev ω) hij
    have h2 := sqrt_add_sqrt_le (hdu i) (hdu j)
    exact hle.trans (mul_le_mul_of_nonneg_left (by linarith) hK.le)

end Locking
