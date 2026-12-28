/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Fibre
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Archimedean bounds for all embeddings from the checked integral coefficients. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

theorem norm_int (u : ℤ) : ‖(u:ℂ)‖ = (u.natAbs:ℝ) := by
  rw [Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem Six.estimate (a : Six) {w : ℂ} {R : ℕ} {M : ℝ} (h : ‖w‖ ≤ (R:ℝ)*M) (hm : 1 ≤ M) :
    ‖a.ev w‖ ≤ (a.size R:ℝ)*M^5 := by
  have b (c : ℤ) (i : ℕ) (hi : i ≤ 5) :
      ‖c*w^i‖ ≤ ((c.natAbs:ℝ)*R^i)*M^5 := by
    rw [norm_mul,norm_int,norm_pow,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply (pow_le_pow_left₀ (norm_nonneg w) h i).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm hi) (by positivity)
  have b0 (c : ℤ) := b c 0 (by decide)
  have b1 (c : ℤ) := b c 1 (by decide)
  unfold ev size
  push_cast
  simp only [add_mul]
  have add {x y : ℂ} {u v : ℝ} (a : ‖x‖ ≤ u) (b : ‖y‖ ≤ v) :
      ‖x+y‖ ≤ u+v := (norm_add_le ..).trans (add_le_add a b)
  simpa only [pow_zero,mul_one,pow_one] using
    add (add (add (add (add (b0 a.c0) (b1 a.c1)) (b a.c2 2 (by decide)))
      (b a.c3 3 (by decide))) (b a.c4 4 (by decide))) (b a.c5 5 (by decide))

theorem ShapeOK.radius {s : Spec} {w : ℂ} (a : ShapeOK s) (h : s.g.Root w) : ‖w‖ ≤ 64 := by
  by_contra! e
  have t := s.g.estimate (w:=w) (R:=1) (M:=‖w‖) (by simp) (by linarith)
  rw [← h,norm_pow,show (6:ℕ)=5+1 by rfl,pow_succ] at t
  have z : ((s.g.size 1):ℝ) ≤ 64 := by exact_mod_cast a.small
  have k := mul_lt_mul_of_pos_left (z.trans_lt e) (by positivity : 0 < ‖w‖^5)
  linarith

theorem Row.estimate (u : Row) {w z : ℂ} (h : ‖w‖ ≤ 64) (t : ‖z‖ ≤ 1) :
    ‖u.value w z‖ ≤ (u.weight 64:ℝ) := by
  induction u with
  | nil => simp [value,weight]
  | cons a x ih =>
    have b := a.estimate (w:=w) (R:=64) (M:=1) (by simpa) le_rfl
    rw [one_pow,mul_one] at b
    rw [value,weight,Nat.cast_add]
    apply (norm_add_le ..).trans
    rw [norm_mul]
    exact add_le_add b ((mul_le_of_le_one_left (norm_nonneg _) t).trans ih)

end Atlas
