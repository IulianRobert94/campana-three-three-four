/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Harmonic.Algebraic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! A single homogeneous scaling controls both choices of coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open LocalJet.Mode (cubic)
open Campana (Primitive)

section Coordinates
variable {K : Type*} [Field K] {w t c : K} {X Y Z : ℤ}
variable {b : K}

def num (both : Bool) (t : K) := if both then t-1 else t
def den (both : Bool) (t : K) := if both then t+1 else 1

theorem ratio (both : Bool) (t : K) (hb : b ≠ 0) :
    (num both t*b)/(den both t*b) = select both t := by
  rw [mul_div_mul_right _ _ hb]
  cases both <;> simp [num,den,select,flip]

theorem scale_ne (e : c*b^10=1) : b ≠ 0 := by
  intro u
  rw [u,zero_pow (by decide : 10 ≠ 0),mul_zero] at e
  exact zero_ne_one e

theorem scale_inv (e : c*b^10=1) (ht : t≠0) : (-c/t^10)*(t*b)^10= -1 := by
  rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ ht),neg_mul,e]

theorem num_map {L : Type*} [Field L] (both : Bool) (σ : K →+* L) (x : K) :
    σ (num both x) = num both (σ x) := by cases both <;> simp [num]

theorem den_map {L : Type*} [Field L] (both : Bool) (σ : K →+* L) (x : K) :
    σ (den both x) = den both (σ x) := by cases both <;> simp [den]

end Coordinates

variable {X Y Z : ℤ} {p : Nat.Primes} {w t c : PadicAlgCl p.val}
  {v i j f g h y : ℝ}
variable {b : PadicAlgCl p.val} {U : ℕ}

theorem Site.normalized (s : Site p X Y Z w t c v i j f g h y)
    (e : VExact p.val (c*b^10) 0) :
    -(11*δ p+21*γ p)/10 ≤ padVal b ∧ padVal b ≤ 0 := by
  have hb : b≠0 := by
    intro k
    apply e.ne
    rw [k,zero_pow (by decide : 10 ≠ 0),mul_zero]
  have z := s.vy.mul ((vExact_padVal hb).pow 10)
  rw [Nat.cast_ofNat] at z
  constructor <;> linarith [s.common,z.unique e]

private theorem tilt (both : Bool) (t0 : t≠0) (t1 : t-1≠0) (t2 : t+1≠0) :
    min (padVal t) 0 ≤ min (padVal (num both t)) (padVal (den both t)) ∧
    min (padVal (num both t)) (padVal (den both t)) ≤ min (padVal t) 0 + δ p := by
  have u := vExact_padVal t0
  have n := (marks p).1
  have o : VExact p.val (1:PadicAlgCl p.val) 0 := VExact.one
  cases both
  · simp only [num,den,Bool.false_eq_true,ite_false,o.padVal]
    exact ⟨le_rfl,by linarith⟩
  simp only [num,den,ite_true]
  rcases le_or_gt 0 (padVal t) with g|g
  · rw [min_eq_right g,zero_add]
    have a := (vExact_padVal t1)
    have b := (vExact_padVal t2)
    refine ⟨le_min (a.bound_iff.mp ((u.bound.mono g).sub o.bound))
      (b.bound_iff.mp ((u.bound.mono g).add o.bound)),?_⟩
    apply (two p).bound_iff.mp
    apply ((b.bound.mono (min_le_right ..)).sub (a.bound.mono (min_le_left ..))).congr
    ring
  rw [(u.sub_of_lt o.bound g).padVal,(u.add_of_lt o.bound g).padVal,min_self,min_eq_left g.le]
  exact ⟨le_rfl,by linarith⟩

theorem scaled (both : Bool) (s : Primitive U X Y Z) (f : Point X Y Z w t c) (e : c*b^10=1) :
    hex.padMin (num both t*b) (den both t*b) ≤ δ p ∧
    -(11*δ p+21*γ p)/15 ≤ hex.padMin (num both t*b) (den both t*b) := by
  obtain ⟨t0,t1,t2,_⟩ := f.factors s.toData
  have u := vExact_padVal t0
  have w0 : -(11*δ p+21*γ p)/10 ≤ min (padVal t) 0 + padVal b ∧
      min (padVal t) 0 + padVal b ≤ 0 := by
    rcases le_or_gt 0 (padVal t) with H|H
    · obtain ⟨_,_,_,_,_,_,_,a⟩ := f.values s.toData (u.bound.mono H)
      rw [min_eq_right H,zero_add]
      exact a.normalized (by rw [e]; exact VExact.one)
    obtain ⟨_,_,_,_,_,_,_,a⟩ := (f.reciprocal s.toData t0).values s.swap.toData
      (u.inv.bound.mono (by linarith))
    rw [min_eq_left H.le,← (u.mul (vExact_padVal (scale_ne e))).padVal]
    exact a.normalized (by rw [scale_inv e t0]; exact VExact.one.neg)
  have nx : num both t ≠ 0 := by cases both <;> first | exact t0 | exact t1
  have ny : den both t ≠ 0 := by cases both <;> first | exact one_ne_zero | exact t2
  have bv := vExact_padVal (scale_ne e)
  rw [padMin,((vExact_padVal nx).mul bv).padVal,((vExact_padVal ny).mul bv).padVal,min_add_add_right]
  norm_num [Shape.n]
  constructor <;> linarith [tilt both t0 t1 t2,(marks p).1]

end Harmonic
