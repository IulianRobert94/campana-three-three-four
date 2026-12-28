/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Global
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Explicit bounds with a free parameter U supporting the omitted primes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Real
open LocalJet (Mode)

variable {A : Mode} {r : Cover} {s : Spec} {X Y Z : ℤ} {N E R U W : ℕ}

structure Budget (A : Mode) (s : Spec) (R W N E : ℕ) : Prop where
  mask : Mask s R
  compatible : Suitable A s
  pos : 1 ≤ R
  size : R ≤ 2^W
  base : 1000+s.bits ≤ N
  num : A.rate*s.bits+A.scale*s.weight+s.deg*(19+W) < (A.rate-A.scale)*N
  out : s.deg ≤ (A.rate-A.scale)*E

private theorem log_bound {n a : ℕ} (h : 1 ≤ n) (b : n ≤ 2^a) :
    log n ≤ a*log 2 := by
  have x : (0:ℝ) < n := by exact_mod_cast h
  have u := log_le_log x (show (n:ℝ) ≤ 2^a by exact_mod_cast b)
  rwa [log_pow] at u

theorem height (hr : Good r) (s0 : Data X Y Z) (plan : Budget A r.s R W N E)
    (hu : 1 ≤ U) (reg : ∀ p, Orders r.s p X Y Z ∨ 1 ≤ ν p U) (hi : Z.natAbs ≤ X.natAbs) :
    log X.natAbs < N*log 2 + E*log U := by
  by_contra! h
  have d0 := hr.shape.deg_pos
  have d1 : r.s.deg ≤ 48 := by
    unfold Spec.deg
    exact_mod_cast (show 2*r.s.n ≤ 48 by have := hr.shape.deg.2; omega)
  have bd := log_bound hr.shape.den.1 hr.shape.logD
  have br := log_bound plan.pos plan.size
  have nn := log_nonneg (show (1:ℝ) ≤ U by exact_mod_cast hu)
  have l0 : 0 < log 2 := by linarith [log_two_gt_d9]
  have lim : 9 ≤ archCost A r.s X := by
    rw [archCost,← sub_le_iff_le_add',le_div_iff₀ d0]
    have n0 : 1000+(r.s.bits:ℝ) ≤ N := by exact_mod_cast plan.base
    have le : 1000*log 2 ≤ r.s.weight*log 2 + log X.natAbs-log r.s.D := by
      linarith only [h,bd,mul_le_mul_of_nonneg_right n0 l0.le,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) r.s.weight) l0.le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) E) nn]
    have g := mul_le_mul_of_nonneg_left le A.pos.le
    rcases A.calc_scale with e|e <;> rw [e] at g ⊢ <;>
      linarith only [g,d1,log_two_gt_d9,mul_nonneg l0.le d0.le]
  have ge := global_ledger hr plan.compatible s0 plan.mask reg hi lim
  rw [archCost,div_le_iff₀ d0,add_mul,add_mul,add_mul,add_mul,div_mul_cancel₀ _ d0.ne'] at ge
  have pos : 0 < A.rate - A.scale := by
    cases A <;> norm_num [Mode.rate,Mode.first,Mode.second,Mode.scale,Mode.geo,Shape.n]
  have pa : 0 ≤ A.rate := by linarith [A.pos]
  linarith only [ge,mul_le_mul_of_nonneg_left h pos.le,mul_le_mul_of_nonneg_left bd pa,
    mul_lt_mul_of_pos_right plan.num l0,mul_le_mul_of_nonneg_right plan.out nn,
    mul_le_mul_of_nonneg_left br d0.le]

theorem cutoff (hr : Good r) (s0 : Data X Y Z) (plan : Budget A r.s R W N E)
    (hu : 1 ≤ U) (reg : ∀ p, Orders r.s p X Y Z ∨ 1 ≤ ν p U) (hi : Z.natAbs ≤ X.natAbs) :
    X.natAbs < 2^N * U^E := by
  by_contra! h
  have up : (0:ℝ) < U := by exact_mod_cast hu
  have m : (2:ℝ)^N * U^E ≤ X.natAbs := by exact_mod_cast h
  have u := log_le_log (by positivity) m
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at u
  exact (height hr s0 plan hu reg hi).not_ge u

end Atlas
