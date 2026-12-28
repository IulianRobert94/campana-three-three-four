/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Mordell.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! An exact lattice restriction from a simple root of a binary cubic. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Mordell
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

namespace Form

variable {R : Type*} [CommRing R]

def value (f : Form) (u v : R) : R :=
  (f.a:R)*u^3 + (f.b:R)*u^2*v + (f.c:R)*u*v^2 + (f.d:R)*v^3

def co (f : Form) (r u v : R) : R :=
  (f.a:R)*(u^2+u*(r*v)+(r*v)^2) + (f.b:R)*(u+r*v)*v + (f.c:R)*v^2

theorem delta (f : Form) (r u v : ℤ) :
    f.value u v - f.value r 1*v^3 = (u-r*v)*f.co r u v := by
  unfold value co
  ring

theorem hom (f : Form) (u v c : ℤ) :
    f.value (u*c) (v*c) = f.value u v*c^3 := by
  unfold value
  ring

end Form

structure Cut (p k L : ℕ) (f : Form) (m u v : ℤ) : Prop where
  prime : p.Prime
  depth : 72 ≤ k
  scale : m ≠ 0
  fst : |u| < 2^L
  snd : |v| < 2^L
  eq : f.value u v = m*(p:ℤ)^k

variable {p k L I J : ℕ} {f : Form} {m u v r a b c d : ℤ}

namespace Cut
variable (w : Cut p k L f m u v)
include w

theorem nonzero : f.value u v ≠ 0 := by
  rw [w.eq]
  exact mul_ne_zero w.scale (pow_ne_zero _ (by exact_mod_cast w.prime.ne_zero))

theorem divides : (p:ℤ)^72 ∣ f.value u v := by
  rw [w.eq]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ w.depth) _

theorem residue : f.value (u:ZMod p) v = 0 := by
  have t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
    ((dvd_pow_self (p:ℤ) (by decide : 72 ≠ 0)).trans w.divides)
  unfold Form.value at t ⊢
  push_cast at t
  exact t

theorem lift (up : (p:ℤ)^72 ∣ f.value r 1)
    (smooth : f.co (r:ZMod p) u v ≠ 0) : (p:ℤ)^72 ∣ u-r*v := by
  have cop : IsCoprime (p:ℤ) (f.co r u v) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    rw [Int.natAbs_natCast]
    apply w.prime.coprime_iff_not_dvd.mpr
    intro l
    have e := vanish.mpr l
    unfold Form.co at e smooth
    push_cast at e
    exact smooth e
  apply cop.pow_left.dvd_of_dvd_mul_right
  rw [← Form.delta]
  exact dvd_sub w.divides (dvd_mul_of_dvd_left up _)

omit w in
theorem cross (h : (p:ℤ)^72 ∣ u-r*v) (e : (p:ℤ)^72 ∣ a-r*b) :
    (p:ℤ)^72 ∣ u*b-v*a := by
  rw [show u*b-v*a = b*(u-r*v)-v*(a-r*b) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right e _)

theorem bound (a b : ℤ) :
    |u*b-v*a| ≤ (|a|+|b|)*2^L := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul_of_nonneg_right w.fst.le (abs_nonneg b),
    mul_le_mul_of_nonneg_right w.snd.le (abs_nonneg a)]

theorem line (h : (p:ℤ)^72 ∣ u-r*v)
    (t : (p:ℤ)^72 ∣ a-r*b ∧ (|a|+|b|)*2^L < (p:ℤ)^72 ∧
        (a ≠ 0 ∨ b ≠ 0) ∧ f.value a b = 0) : False := by
  have l := sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd (cross h t.1)
    ((w.bound _ _).trans_lt t.2.1))
  have z := w.nonzero
  rcases t.2.2.1 with h|h
  · have g := mul_ne_zero z (pow_ne_zero 3 h)
    rw [← Form.hom,← l, mul_comm u a,mul_comm u b,Form.hom,t.2.2.2,zero_mul] at g
    exact g rfl
  · have g := mul_ne_zero z (pow_ne_zero 3 h)
    rw [← Form.hom,l,mul_comm v a,mul_comm v b,Form.hom,t.2.2.2,zero_mul] at g
    exact g rfl

theorem pin (h : (p:ℤ)^72 ∣ u-r*v)
    (t : (p:ℤ)^72 ∣ a-r*b ∧ (p:ℤ)^72 ∣ c-r*d ∧ (|a|+|b|)*2^L < (p:ℤ)^72 ∧
      (|c|+|d|)*2^L < (p:ℤ)^72 ∧ a*d ≠ b*c) : False := by
  have i := Int.eq_zero_of_abs_lt_dvd (cross h t.1) ((w.bound _ _).trans_lt t.2.2.1)
  have j := Int.eq_zero_of_abs_lt_dvd (cross h t.2.1) ((w.bound _ _).trans_lt t.2.2.2.1)
  have e := sub_ne_zero.mpr t.2.2.2.2
  have hu : u = 0 := (mul_eq_zero.mp (show (a*d-b*c)*u=0 by
    linear_combination a*j-c*i)).resolve_left e
  have hv : v = 0 := (mul_eq_zero.mp (show (a*d-b*c)*v=0 by
    linear_combination b*j-d*i)).resolve_left e
  exact w.nonzero (by simp [hu,hv,Form.value])

end Cut

end Mordell
