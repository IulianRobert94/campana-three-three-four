/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Mordell.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Bounds on the small norm and the imaginary coefficient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Mordell
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {x y T D u v a b c : ℤ}

namespace Descent
variable (h : Descent D x y T u v a b c)
include h

theorem positive : 0 < y := lt_of_le_of_lt (sq_nonneg _) h.hv

theorem bound_neg (d : D < 0) : 1 ≤ b ∧ b ≤ -D := by
  have p := h.positive
  have l := mul_neg_of_neg_of_pos d (sq_pos_of_ne_zero h.nv)
  have f := mul_lt_mul_of_neg_left h.hv d
  constructor
  · by_contra! e
    have := mul_nonpos_of_nonneg_of_nonpos p.le (by omega : b ≤ 0)
    nlinarith only [this,h.small,l,sq_nonneg u]
  · by_contra! e
    have := mul_le_mul_of_nonneg_left (show 1-D ≤ b by omega) p.le
    nlinarith only [this,h.small,h.hu,f]

theorem bound_pos (d : 0 < D) : -D < b ∧ b < 0 := by
  have p := h.positive
  have l := mul_pos d (sq_pos_of_ne_zero h.nv)
  have f := mul_lt_mul_of_pos_left h.hv d
  constructor
  · by_contra! e
    have := mul_le_mul_of_nonneg_left e p.le
    nlinarith only [this,h.small,f,sq_nonneg u]
  · by_contra! e
    have := mul_le_mul_of_nonneg_left (show 1 ≤ b by have := h.nb; omega) p.le
    nlinarith only [this,h.small,h.hu,l]

private theorem polynomials (d : 1 ≤ |D| ∧ |D| ≤ 7) :
    (P D u v)^2 ≤ (81*|D|)*y^3 ∧ (Q D u v)^2 ≤ 100*y^3 := by
  have pos := h.positive
  have pd := abs_nonneg D
  have vv : |D*v^2| ≤ |D| * y := by
    rw [abs_mul,abs_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left h.hv.le pd
  have small := mul_le_mul_of_nonneg_right d.2 pos.le
  have pol : (1+3*|D|)^2 ≤ 81*|D| := by
    nlinarith only [d.1,mul_le_mul_of_nonneg_right d.2 pd]
  have h₁ : (u^2+3*D*v^2)^2 ≤ (81*|D|)*y^2 := by
    have l : |u^2+3*D*v^2| ≤ (1+3*|D|)*y :=
      abs_le.mpr (by constructor <;> linarith [h.hu,abs_le.mp vv,sq_nonneg u])
    have sq := pow_le_pow_left₀ (abs_nonneg _) l 2
    rw [sq_abs,mul_pow] at sq
    exact sq.trans (mul_le_mul_of_nonneg_right pol (sq_nonneg _))
  have h₂ : (3*u^2+D*v^2)^2 ≤ (10*y)^2 := by
    have l : |3*u^2+D*v^2| ≤ 10*y :=
      abs_le.mpr (by constructor <;> linarith [h.hu,abs_le.mp vv,sq_nonneg u])
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) l 2
  constructor
  · rw [show P D u v=u*(u^2+3*D*v^2) by unfold P; ring,mul_pow]
    exact (mul_le_mul h.hu h₁ (sq_nonneg _) pos.le).trans_eq (by ring)
  · rw [show Q D u v=v*(3*u^2+D*v^2) by unfold Q; ring,mul_pow]
    exact (mul_le_mul h.hv.le h₂ (sq_nonneg _) pos.le).trans_eq (by ring)

theorem bound_c (d : 1 ≤ |D| ∧ |D| ≤ 7) (eq : x^2-D*T^2=y^3) (sep : 9*|D| * T^2 < y^3) :
    c.natAbs ≤ 14 := by
  obtain ⟨hp,hq⟩ := h.polynomials d
  have pos := h.positive
  have y3 : 0 < y^3 := by positivity
  have tx : 9*x^2 ≤ 10*y^3 := by
    linarith [mul_le_mul_of_nonneg_right (le_abs_self D) (sq_nonneg T)]
  have p : (T*P D u v)^2 ≤ (3*y^3)^2 := by
    have q := mul_le_mul_of_nonneg_left hp (sq_nonneg T)
    nlinarith only [q,mul_le_mul_of_nonneg_right sep.le y3.le]
  have q : (x*Q D u v)^2 ≤ (11*y^3)^2 := by
    have r := mul_le_mul tx hq (sq_nonneg _) (by linarith)
    nlinarith only [r,sq_nonneg (y^3)]
  have up : |y^3*c| ≤ 14*y^3 := by
    rw [← h.im]
    refine (abs_sub _ _).trans ?_
    have f : |T*P D u v| ≤ 3*y^3 := by nlinarith only [p,y3,sq_abs (T*P D u v)]
    have g : |x*Q D u v| ≤ 11*y^3 := by nlinarith only [q,y3,sq_abs (x*Q D u v)]
    linarith
  rw [abs_mul,abs_of_pos y3,mul_comm (14:ℤ),Int.abs_eq_natAbs] at up
  exact_mod_cast (le_of_mul_le_mul_left up y3)

end Descent

end Mordell
