/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Mordell.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The final binary cubic and the two-adic divisibility of a determinant. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Mordell
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

def G (z v : ℤ) := z^3 + 3*z*v^2 - 2*v^3

def slope (A B z v : ℤ) := (A*v)^2+(A*v)*(B*z)+(B*z)^2+3*B^2*v^2

theorem difference (A B z v : ℤ) :
    G A B*v^3-G z v*B^3 = (A*v-B*z)*slope A B z v := by
  unfold G slope
  ring

structure Trapped (k : ℕ) (z v : ℤ) : Prop where
  odd : ¬2 ∣ v
  even : 2 ∣ z
  close : |z| ≤ 3*|v|
  short : |v| < 2^70
  eq : G z v = -(2:ℤ)^k

theorem trapped {u v y : ℤ} {k : ℕ} (h : Window 2 y ((2:ℤ)^k))
    (e : u^2-2*v^2= -y)
    (f : u^3+3*u^2*v+6*u*v^2+2*v^3= -(2:ℤ)^k) (hv : v^2 < y) :
    Trapped k (u+v) v := by
  have ue : ¬ 2 ∣ u := by
    intro g
    apply h.unit
    have d : 2 ∣ u^2 := dvd_pow g (by decide : 2 ≠ 0)
    norm_num
    omega
  have l : 2 ∣ (2:ℤ)^k := divide.mp
    ((dvd_pow_self 2 (by decide : 72 ≠ 0)).trans h.depth)
  have eg : G (u+v) v = -(2:ℤ)^k := by unfold G; linear_combination f
  have dv : 2 ∣ u+v := by
    have q : 2 ∣ u^2*(u+v) := by
      rw [show u^2*(u+v)= -(2:ℤ)^k-2*(u^2*v+3*u*v^2+v^3) by linear_combination f]
      exact dvd_sub (dvd_neg.mpr l) (dvd_mul_right _ _)
    have c := Int.isCoprime_two_left.mpr (show Odd u from by
      rw [Int.odd_iff]; omega)
    exact c.pow_right.dvd_of_dvd_mul_left q
  refine ⟨by omega,dv,?_,abs_lt_of_sq_lt_sq (hv.trans (h.evenSize rfl)) (by positivity),eg⟩
  have t : |u| ≤ 2*|v| := by
    have := sq_abs u
    have := sq_abs v
    nlinarith [abs_nonneg v,abs_nonneg u,sq_nonneg v,sq_abs u]
  exact (abs_add_le _ _).trans (by linarith)

abbrev Compatible (h : ℕ) (A B : ℤ) : Prop :=
  0 < B ∧ 2 ∣ A ∧ ¬2 ∣ B ∧ 2^h ∣ G A B

variable {z v A B C D : ℤ} {h k l K : ℕ}

namespace Trapped
variable (t : Trapped k z v)
include t

theorem nz : v ≠ 0 := by
  rintro rfl
  exact t.odd (dvd_zero _)

theorem odd_slope (p : Compatible h A B) : IsCoprime 2 (slope A B z v) := by
  have ev : (z:ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr t.even
  have ea : (A:ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr p.2.1
  have ov : (v:ZMod 2) ≠ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr t.odd
  have ob : (B:ZMod 2) ≠ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr p.2.2.1
  apply Int.isCoprime_iff_nat_coprime.mpr
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  intro u
  have g := vanish.mpr u
  unfold slope at g
  push_cast at g
  rw [ea,ev] at g
  have tb : ∀ i j : ZMod 2, i ≠ 0 → j ≠ 0 →
      (0*i)^2+(0*i)*(j*0)+(j*0)^2+3*j^2*i^2 ≠ 0 := by decide +kernel
  exact tb _ _ ov ob g

theorem divisible (p : Compatible h A B) (lo : h ≤ k) :
    2^h ∣ A*v-B*z := by
  apply (t.odd_slope p).pow_left.dvd_of_dvd_mul_right
  rw [← difference,t.eq]
  exact dvd_sub (dvd_mul_of_dvd_left p.2.2.2 _)
    (dvd_mul_of_dvd_left (dvd_neg.mpr (pow_dvd_pow _ lo)) _)

theorem incompatible (det : A*D ≠ B*C) (a : A*v-B*z = 0) (b : C*v-D*z = 0) : False := by
  apply det
  apply mul_right_cancel₀ t.nz
  linear_combination D*a-B*b

end Trapped

end Mordell
