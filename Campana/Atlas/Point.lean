/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Flip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Primitive relations in the three prescribed multiplicities and points above them. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

structure Orders (s : Spec) (p : Nat.Primes) (X Y Z : ℤ) : Prop where
  left : ν p X = 0 ∨ (s.k:ℝ) ≤ ν p X
  right : ν p Y = 0 ∨ (2:ℝ) ≤ ν p Y
  high : ν p Z = 0 ∨ (s.l:ℝ) ≤ ν p Z

structure Point {K : Type*} [Field K] (s : Spec) (m : Chart) (X Y Z : ℤ) (w t c : K) : Prop where
  shape : ShapeOK s
  ok : Valid s m
  root : s.g.Root w
  ne : c ≠ 0
  first : m.A.value w (t^2) = c*X
  last : m.C.value w (t^2) = c*(-Z:K)

variable {s : Spec} {m : Chart} {r : Cover} {X Y Z : ℤ} {K : Type*} [Field K] {w t c : K}

namespace Point
variable (h : Point s m X Y Z w t c)
include h

theorem second (a : Data X Y Z) : m.B.value w (t^2) = c*(-Y:K) := by
  rw [← h.ok.balance,h.first,h.last,← a.sum,Int.cast_add]
  ring

theorem map {L : Type*} [Field L] (σ : K →+* L) :
    Point s m X Y Z (σ w) (σ t) (σ c) := by
  refine ⟨h.shape,h.ok,h.root.map σ,(map_ne_zero _).mpr h.ne,?_,?_⟩
  · simpa only [Row.value_map,map_mul,map_pow,map_intCast] using congrArg σ h.first
  · simpa only [Row.value_map,map_mul,map_pow,map_intCast,map_neg] using congrArg σ h.last

theorem factors [CharZero K] (d : Data X Y Z) :
    t ≠ 0 ∧ t-1 ≠ 0 ∧ t+1 ≠ 0 ∧ m.F.value w (t^2) ≠ 0 ∧ m.G.value w (t^2) ≠ 0 ∧
    m.H.value w (t^2) ≠ 0 ∧ m.Q.value w (t^2) ≠ 0 := by
  have a : m.A.value w (t^2) ≠ 0 := by rw [h.first]; exact mul_ne_zero h.ne (by exact_mod_cast d.hx)
  have b : m.B.value w (t^2) ≠ 0 := by
    rw [h.second d]; exact mul_ne_zero h.ne (neg_ne_zero.mpr (by exact_mod_cast d.hy))
  have g : m.C.value w (t^2) ≠ 0 := by
    rw [h.last]; exact mul_ne_zero h.ne (neg_ne_zero.mpr (by exact_mod_cast d.hz))
  rw [h.ok.factorA h.root] at a
  rw [h.ok.factorB h.root] at b
  rw [h.ok.factorC h.root] at g
  obtain ⟨hk,hl,hj,_⟩ := h.shape.ord
  simp only [mul_ne_zero_iff,ne_eq,pow_eq_zero_iff (by decide : 2 ≠ 0),
    pow_eq_zero_iff (show s.k ≠ 0 by omega),pow_eq_zero_iff (show s.l ≠ 0 by omega),
    pow_eq_zero_iff (show s.j ≠ 0 by omega)] at a b g
  refine ⟨?_,a.1.2.1,a.1.2.2,a.2.2,g.2.1,g.2.2,b.2⟩
  have t0 := h.ok.branch.1
  rcases (by omega : m.i=1 ∨ m.o=1) with hi|ho
  · simpa only [hi,pow_one,ne_eq,pow_eq_zero_iff (by decide : 2 ≠ 0)] using a.2.1
  · simpa only [ho,pow_one,ne_eq,pow_eq_zero_iff (by decide : 2 ≠ 0)] using g.1.2

omit h in
theorem reciprocal (hr : Good r) (ht : t ≠ 0) (f : Point r.s r.front X Y Z w t c) :
    Point r.s r.back X Y Z w t⁻¹ (c/t^(2*r.s.n)) := by
  have a := hr.degrees
  refine ⟨hr.shape,hr.back,f.root,div_ne_zero f.ne (pow_ne_zero _ ht),?_,?_⟩
  · rw [← Row.same_value hr.revA,inv_pow,Row.flip_value _ _ (by omega) _ (pow_ne_zero _ ht),
      f.first,pow_mul,div_mul_eq_mul_div]
  · rw [← Row.same_value hr.revC,inv_pow,Row.flip_value _ _ (by omega) _ (pow_ne_zero _ ht),
      f.last,pow_mul,div_mul_eq_mul_div]

end Point

def pencil {K : Type*} [CommRing K] (m : Chart) (w x z t : K) :=
  z * m.A.value w (t^2) + x * m.C.value w (t^2)

theorem point_of_eq [CharZero K] (hs : ShapeOK s) (hm : Valid s m)
    (d : Data X Y Z) (hw : s.g.Root w) (e : pencil m w (X:K) Z t = 0) :
    ∃ c, Point s m X Y Z w t c := by
  have hx : (X:K) ≠ 0 := by exact_mod_cast d.hx
  have hD : (s.D:K) ≠ 0 := by exact_mod_cast hs.den.1.ne'
  unfold pencil at e
  have a : m.A.value w (t^2) ≠ 0 := by
    intro u
    rw [u,mul_zero,zero_add] at e
    have v := (mul_eq_zero.mp e).resolve_left hx
    have w0 := hm.restore hw (t^2)
    rw [u,v,mul_zero,mul_zero,add_zero] at w0
    exact hD w0.symm
  refine ⟨m.A.value w (t^2)/X,hs,hm,hw,div_ne_zero a hx,(div_mul_cancel₀ _ hx).symm,?_⟩
  field_simp
  linear_combination e

end Atlas
