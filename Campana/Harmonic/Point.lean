/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Harmonic.Bezout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The harmonic chart is reciprocal under interchange of the two order-three entries. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Campana (Primitive)

structure Point {K : Type*} [Field K] (X Y Z : ℤ) (w t c : K) : Prop where
  root : w^2 = -2
  ne : c ≠ 0
  first : A w t = c * X
  last : C w t = c * Z

variable {K : Type*} [Field K] {w t c : K} {X Y Z : ℤ}

theorem point_of_eq [CharZero K] (s : Data X Y Z) (hw : w^2 = -2)
    (e : pencil w (X:K) (Z:K) t = 0) : ∃ c, Point X Y Z w t c := by
  have x : (X:K) ≠ 0 := by exact_mod_cast s.hx
  unfold pencil at e
  have a : A w t ≠ 0 := by
    intro h
    rw [h,mul_zero,zero_sub,neg_eq_zero] at e
    have d := bezout hw t
    rw [h,(mul_eq_zero.mp e).resolve_left x,mul_zero,mul_zero,zero_add] at d
    exact (by exact_mod_cast (show denom ≠ 0 by decide +kernel) : (denom:K) ≠ 0) d.symm
  refine ⟨A w t / X,hw,div_ne_zero a x,(div_mul_cancel₀ _ x).symm,?_⟩
  field_simp
  linear_combination -e

theorem flipA (hw : w^2 = -2) (ht : t≠0) : t^10 * A w t⁻¹ = -B w t := by
  have g : t^3 * F w t⁻¹ = w * G w t := by
    unfold F G
    field_simp
    linear_combination (-12*t^2+8)*hw
  rw [A,show t^10*(2*F w t⁻¹^3) = 2*t*(t^3 * F w t⁻¹)^3 by ring,g,mul_pow,cube hw,B]
  ring

theorem flipC (w : K) (ht : t≠0) : t^10 * C w t⁻¹ = -C w t := by
  have g : t^2 * H w t⁻¹ = H w t := by unfold H; field_simp; ring
  unfold C
  rw [show t^10*(w*(t⁻¹-1)*(t⁻¹+1)*H w t⁻¹^4) =
    w*(1-t)*(1+t)*(t^2*H w t⁻¹)^4 by field_simp,g]
  ring

namespace Point
variable (h : Point X Y Z w t c)
include h

theorem second (s : Data X Y Z) : B w t = c * Y := by
  have a := balance h.root t
  rw [h.first,h.last,← s.sum,Int.cast_add] at a
  linear_combination a

theorem map {L : Type*} [Field L] (σ : K →+* L) :
    Point X Y Z (σ w) (σ t) (σ c) := by
  refine ⟨by rw [← map_pow,h.root,map_neg,map_ofNat], (map_ne_zero _).mpr h.ne,?_,?_⟩
  · simpa only [A,F,map_mul,map_add,map_pow,map_one,map_ofNat,map_sub,map_intCast] using
      congrArg σ h.first
  · simpa only [C,H,map_mul,map_add,map_pow,map_one,map_ofNat,map_sub,map_intCast] using
      congrArg σ h.last

theorem factors [CharZero K] (s : Data X Y Z) :
    t ≠ 0 ∧ t-1 ≠ 0 ∧ t+1 ≠ 0 ∧ F w t ≠ 0 ∧ G w t ≠ 0 ∧ H w t ≠ 0 := by
  have a : A w t ≠ 0 := by rw [h.first]; exact mul_ne_zero h.ne (by exact_mod_cast s.hx)
  have b : B w t ≠ 0 := by rw [h.second s]; exact mul_ne_zero h.ne (by exact_mod_cast s.hy)
  have d : C w t ≠ 0 := by rw [h.last]; exact mul_ne_zero h.ne (by exact_mod_cast s.hz)
  simp only [A,B,C,ne_eq,mul_eq_zero,not_or,pow_eq_zero_iff (by decide : 3 ≠ 0),
    pow_eq_zero_iff (by decide : 4 ≠ 0)] at a b d
  exact ⟨b.1.2,d.1.1.2,d.1.2,a.2,b.2,d.2⟩

theorem reciprocal (s : Data X Y Z) (ht : t≠0) :
    Point Y X Z w t⁻¹ (-c/t^10) := by
  refine ⟨h.root,div_ne_zero (neg_ne_zero.mpr h.ne) (pow_ne_zero _ ht),?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 10 ht)
    rw [flipA h.root ht,h.second s,← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ ht),neg_mul]
  · apply mul_left_cancel₀ (pow_ne_zero 10 ht)
    rw [flipC w ht,h.last,← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ ht),neg_mul]

end Point

end Harmonic
