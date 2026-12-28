/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import OrderBound.Height
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The entire nonunit question reduces to small coefficients in a single dyadic congruence. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace OrderBound
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Real
variable {X Y Z : ℤ}

private theorem distance (s : Problem X Y Z) (hi : Y.natAbs ≤ X.natAbs) :
    10*log 2 ≤ log X.natAbs - log Z.natAbs ∧ log X.natAbs - 0.002 ≤ log Y.natAbs := by
  have x : 0 < (X.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr s.hx
  have y : 0 < (Y.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr s.hy
  have z : 0 < (Z.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr s.hz
  have a := Ratio.separation s hi
  have b : (2:ℝ)^10*Z.natAbs < X.natAbs := by exact_mod_cast a
  have d := log_lt_log (by positivity) b
  rw [log_mul (by positivity) z.ne',log_pow,Nat.cast_ofNat] at d
  have uv : 1000*(X.natAbs:ℝ) ≤ 1002*Y.natAbs := by
    exact_mod_cast (show 1000*X.natAbs ≤ 1002*Y.natAbs by have := s.sum; omega)
  have f := log_le_sub_one_of_pos (div_pos x y)
  rw [log_div x.ne' y.ne'] at f
  have k : (X.natAbs:ℝ)/Y.natAbs ≤ 1.002 := (div_le_iff₀ y).mpr (by linarith)
  constructor <;> linarith

private theorem cost (s : Problem X Y Z) (hi : Y.natAbs ≤ X.natAbs) :
    0.13385*log Z.natAbs + 0.0968*(log X.natAbs-log Z.natAbs) +
    0.09*log (↑(residual X.natAbs*residual Y.natAbs) : ℝ) ≤
      if 2 ∣ Z.natAbs then 14.659 else 19.557 := by
  have a : 0 < (residual X.natAbs:ℝ) := by
    exact_mod_cast residual_pos (Int.natAbs_pos.mpr s.hx)
  have b : 0 < (residual Y.natAbs:ℝ) := by
    exact_mod_cast residual_pos (Int.natAbs_pos.mpr s.hy)
  rw [Nat.cast_mul,log_mul a.ne' b.ne']
  have p := height s hi
  have z := Ratio.log_base s
  obtain ⟨d,y⟩ := distance s hi
  unfold returnSum feeTwo at p
  split_ifs at p ⊢ <;> linarith only [p,z,d,y,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

theorem region (s : Problem X Y Z) (hi : Y.natAbs ≤ X.natAbs) :
    2^145 ∣ Z.natAbs ∧ Z.natAbs < 2^151 ∧
    X.natAbs < 2^165 ∧ residual X.natAbs * residual Y.natAbs < 512 := by
  have x : 0 < (X.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr s.hx
  have z : 0 < (Z.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr s.hz
  have a := residual_pos (Int.natAbs_pos.mpr s.hx)
  have b := residual_pos (Int.natAbs_pos.mpr s.hy)
  let N := residual X.natAbs*residual Y.natAbs
  have nt : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from Nat.mul_pos a b)
  have nl := log_nonneg nt
  have lb := Ratio.log_base s
  have d := (distance s hi).1
  have k := cost s hi
  have even : 2 ∣ Z.natAbs := by
    by_contra bad
    rw [ite_eq_right bad] at k
    have low : (3:ℝ)^145 ≤ Z.natAbs := by exact_mod_cast s.base_odd bad
    have t := log_le_log (by positivity) low
    rw [log_pow,Nat.cast_ofNat] at t
    linarith only [t,d,nl,k,log_three_gt_d9,log_two_gt_d9]
  rw [ite_eq_left even] at k
  refine ⟨s.high 2 Nat.prime_two even,?_,?_,?_⟩
  · suffices v : (Z.natAbs:ℝ) < 2^151 by exact_mod_cast v
    apply (log_lt_log_iff z (by positivity)).mp
    rw [log_pow,Nat.cast_ofNat]
    linarith only [d,nl,k,log_two_gt_d9]
  · suffices v : (X.natAbs:ℝ) < 2^165 by exact_mod_cast v
    apply (log_lt_log_iff x (by positivity)).mp
    rw [log_pow,Nat.cast_ofNat]
    linarith only [lb,nl,k,log_two_gt_d9]
  · suffices v : (N:ℝ) < 2^9 by exact_mod_cast (v.trans_eq (by norm_num : (2:ℝ)^9 = 512))
    apply (log_lt_log_iff (by linarith) (by positivity)).mp
    rw [log_pow,Nat.cast_ofNat]
    linarith only [lb,d,k,log_two_gt_d9]

end OrderBound
