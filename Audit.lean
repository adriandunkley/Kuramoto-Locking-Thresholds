/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Dunkley
-/
module

public import Locking

/-!
# Axiom audit

Every theorem of the project is listed here with the axioms it depends on. Each check is a
`#guard_msgs` block, so the build fails if any proof starts to depend on anything beyond Lean's
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example on `sorryAx`.
-/

namespace Locking

/-- info: 'Locking.sum_dev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_dev

/-- info: 'Locking.sum_sin_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_sin_sub

/-- info: 'Locking.field_add_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms field_add_const

/-- info: 'Locking.locked_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms locked_solution

/-- info: 'Locking.freq_eq_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms freq_eq_mean

/-- info: 'Locking.continuous_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms continuous_gap

/-- info: 'Locking.locks_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms locks_iff

/-- info: 'Locking.Locks.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Locks.mono

/-- info: 'Locking.abs_dev_le_of_locks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms abs_dev_le_of_locks

/-- info: 'Locking.locks_of_two_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms locks_of_two_mul_le

/-- info: 'Locking.locks_of_spread_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms locks_of_spread_le

/-- info: 'Locking.spread_le_of_locks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms spread_le_of_locks

/-- info: 'Locking.sqrt_add_sqrt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqrt_add_sqrt_le

/-- info: 'Locking.sum_sqrt_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_sqrt_le_two

/-- info: 'Locking.centred_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms centred_bound

/-- info: 'Locking.dev_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dev_two

/-- info: 'Locking.locks_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms locks_two

/-- info: 'Locking.mean_twoCluster' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mean_twoCluster

/-- info: 'Locking.dev_twoCluster_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dev_twoCluster_mem

/-- info: 'Locking.dev_twoCluster_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dev_twoCluster_notMem

/-- info: 'Locking.sum_sqrt_twoCluster' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_sqrt_twoCluster

/-- info: 'Locking.locks_twoCluster' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms locks_twoCluster

/-- info: 'Locking.locks_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms locks_fast

/-- info: 'Locking.sqrt33_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqrt33_bounds

/-- info: 'Locking.x3_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x3_sq

/-- info: 'Locking.x3_quartic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x3_quartic

/-- info: 'Locking.x3_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x3_bounds

/-- info: 'Locking.kappa3_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kappa3_pos

/-- info: 'Locking.kappa3_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kappa3_sq

/-- info: 'Locking.kappa3_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kappa3_eq

/-- info: 'Locking.kappa3_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kappa3_bounds

/-- info: 'Locking.three_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms three_key

/-- info: 'Locking.three_opt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms three_opt

/-- info: 'Locking.dev_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dev_three

/-- info: 'Locking.locks_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms locks_three

/-- info: 'Locking.three_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms three_lower

/-- info: 'Locking.sqrt73_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqrt73_bounds

/-- info: 'Locking.kappa4_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kappa4_sq

/-- info: 'Locking.kappa4_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kappa4_pos

/-- info: 'Locking.kappa4_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kappa4_bounds

/-- info: 'Locking.four_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms four_factor

/-- info: 'Locking.four_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms four_key

/-- info: 'Locking.four_opt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms four_opt

/-- info: 'Locking.dev_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dev_four

/-- info: 'Locking.locks_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms locks_four

end Locking
