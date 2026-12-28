/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Quarter.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The archimedean cost depends on the ratio of the two heights. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Quarter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Real

def Scale (M c : ℝ) : Prop := (3 ≤ M ∧ c=1.43) ∨ (30 ≤ M ∧ c=0.93)

theorem arch {X Z : ℤ} {z : ℂ} {M c : ℝ} (e : 4*z^2*(1-z^2) = (X:ℂ)/Z)
    (big : Scale M c) (hx : (X.natAbs:ℝ)/Z.natAbs ≤ M^2) :
    log (‖z‖^((2:ℝ)/square.n)+‖(1:ℂ)‖^((2:ℝ)/square.n)) ≤
      log c+log M/2 := by
  have lo : 3 ≤ M := by rcases big with h|h <;> linarith
  have cp : 0 < c := by rcases big with h|h <;> linarith
  have mp : 0 < M := by linarith
  have z4 : 4*(z^2)^2 = 4*z^2-(X:ℂ)/Z := by linear_combination -e
  have l := norm_sub_le (4*z^2) ((X:ℂ)/Z)
  rw [← z4] at l
  norm_num [norm_mul,norm_pow,norm_div] at l
  simp only [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at l
  have bound : 2*‖z‖^2 ≤ M+1.25 := by
    by_contra! h
    have d := mul_lt_mul_of_pos_right h (by linarith : 0 < M-0.75)
    have v := mul_lt_mul_of_pos_left (show M-0.75 < 2*‖z‖^2-2 by linarith)
      (by linarith : 0 < 2*‖z‖^2)
    nlinarith only [d,v,l,hx,lo]
  have scale : ‖z‖+1 ≤ c*√M := by
    by_contra! h
    rcases big with ⟨floor,rfl⟩|⟨floor,rfl⟩
    · have lt : 1.73 ≤ √M := Real.le_sqrt_of_sq_le (by linarith)
      have th := mul_le_mul_of_nonneg_right lt (Real.sqrt_nonneg M)
      have cmp := mul_lt_mul_of_pos_right h (by linarith : 0 < ‖z‖+1+1.43*√M-2)
      nlinarith only [th,Real.sq_sqrt mp.le,bound,h,cmp,lt]
    · have lt : 5.47 ≤ √M := Real.le_sqrt_of_sq_le (by linarith)
      have th := mul_le_mul_of_nonneg_right lt (Real.sqrt_nonneg M)
      have cmp := mul_lt_mul_of_pos_right h (by linarith : 0 < ‖z‖+1+0.93*√M-2)
      nlinarith only [th,Real.sq_sqrt mp.le,bound,h,cmp,lt]
  simp only [Shape.n,Nat.cast_ofNat,div_self (by norm_num : (2:ℝ) ≠ 0),rpow_one,norm_one]
  have a := log_le_log (by linarith [norm_nonneg z] : 0 < ‖z‖+1) scale
  rwa [log_mul cp.ne' (by positivity),log_sqrt mp.le] at a

theorem expense :
    square.delta + max 0 (log 8+budget level) ≤ 2.022 := by
  unfold delta budget level
  rw [max_def]
  split_ifs <;> norm_num [Shape.e] <;> beal_num

end Quarter
