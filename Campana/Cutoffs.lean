/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Coefficients
public import Campana.Sparse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Effective bounds for the sizes and the multiplicities of primitive solutions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Campana
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {X Y Z : ℤ} {a b c : ℕ}

private theorem cap_third (hx : X≠0) (hy : Y≠0) (hz : Z≠0) (sum : X+Y=Z)
    (cop : X.natAbs.Coprime Y.natAbs)
    (fx : IsKFull 3 X.natAbs) (fy : IsKFull 2 Y.natAbs) (fz : IsKFull 390 Z.natAbs)
    (large : 1 < Z.natAbs) : False := by
  have xz : X.natAbs.Coprime Z.natAbs := by
    change Int.gcd X Z = 1
    rw [← sum,add_comm,Int.gcd_add_self_right]
    exact cop
  have s := primitive_of_coprime hx hy hz sum xz
  exact Limits.not_high s fx fy large fz

theorem order_bound (ha : 2 ≤ a) (hb : 2 ≤ b) (h : 3 ≤ a ∨ 3 ≤ b)
    (hx : X≠0) (hy : Y≠0) (hz : Z≠0) (sum : X+Y=Z) (cop : X.natAbs.Coprime Y.natAbs)
    (fx : IsKFull a X.natAbs) (fy : IsKFull b Y.natAbs) (fz : IsKFull c Z.natAbs)
    (large : 1 < Z.natAbs) : c < 390 := by
  by_contra! e
  rcases h with t|t
  · exact cap_third hx hy hz sum cop (fx.mono t) (fy.mono hb) (fz.mono e) large
  exact cap_third hy hx hz ((add_comm Y X).trans sum) cop.symm
    (fy.mono t) (fx.mono ha) (fz.mono e) large

theorem indices (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hyp : 1/(a:ℝ) + 1/(b:ℝ) + 1/(c:ℝ) < 1) :
    (3 ≤ a ∨ 3 ≤ b) ∧ (3 ≤ b ∨ 3 ≤ c) ∧ (3 ≤ c ∨ 3 ≤ a) := by
  have x : 0 ≤ 1/(a:ℝ) := by positivity
  have y : 0 ≤ 1/(b:ℝ) := by positivity
  have z : 0 ≤ 1/(c:ℝ) := by positivity
  refine ⟨?_,?_,?_⟩ <;> by_contra! h
  · rw [show a=2 by omega,show b=2 by omega] at hyp
    push_cast at hyp
    linarith
  · rw [show b=2 by omega,show c=2 by omega] at hyp
    push_cast at hyp
    linarith
  · rw [show c=2 by omega,show a=2 by omega] at hyp
    push_cast at hyp
    linarith

/-- All three thresholds are bounded whenever their entries are nonunits. -/
theorem effective (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hyp : 1/(a:ℝ) + 1/(b:ℝ) + 1/(c:ℝ) < 1)
    (hx : X≠0) (hy : Y≠0) (hz : Z≠0) (sum : X+Y=Z) (cop : X.natAbs.Coprime Y.natAbs)
    (fx : IsKFull a X.natAbs) (fy : IsKFull b Y.natAbs) (fz : IsKFull c Z.natAbs) :
    max X.natAbs (max Y.natAbs Z.natAbs) < 2^29221 ∧
    (1 < X.natAbs → a < 390) ∧ (1 < Y.natAbs → b < 390) ∧ (1 < Z.natAbs → c < 390) := by
  have yx : (-Y).natAbs.Coprime Z.natAbs := by
    rw [Int.natAbs_neg]
    change Int.gcd Y Z = 1
    rw [← sum,Int.gcd_add_self_right]
    exact cop.symm
  have zx : Z.natAbs.Coprime (-X).natAbs := by
    rw [Int.natAbs_neg]
    apply Nat.Coprime.symm
    change Int.gcd X Z = 1
    rw [← sum,add_comm,Int.gcd_add_self_right]
    exact cop
  obtain ⟨ab,bc,ca⟩ := indices ha hb hc hyp
  exact ⟨Atlas.hyperbolic ha hb hc hyp hx hy hz sum cop fx fy fz,
    order_bound hb hc bc (neg_ne_zero.mpr hy) hz hx (by omega) yx
      (by rw [Int.natAbs_neg]; exact fy) fz fx,
    order_bound hc ha ca hz (neg_ne_zero.mpr hx) hy (by omega) zx fz
      (by rw [Int.natAbs_neg]; exact fx) fy,
    order_bound ha hb ab hx hy hz sum cop fx fy fz⟩

end Campana
