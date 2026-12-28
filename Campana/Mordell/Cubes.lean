/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Sparse
public import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! A primitive sum of two signed cubes supported at 2 and 3 is small. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Mordell
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {x y : ℤ}

theorem divide {p : ℕ} {a : ℤ} : p ∣ a.natAbs ↔ (p:ℤ) ∣ a :=
  Int.natCast_dvd_natCast.symm.trans Int.dvd_natAbs

theorem vanish {p : ℕ} {a : ℤ} : (a : ZMod p) = 0 ↔ p ∣ a.natAbs :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd a p).trans divide.symm

theorem cop_not (c : IsCoprime x y) {p : ℕ} (big : 1 < p) (a : p ∣ x.natAbs)
    (b : p ∣ y.natAbs) : False := by
  have v := Nat.dvd_gcd a b
  have g : Nat.gcd x.natAbs y.natAbs = 1 := Int.isCoprime_iff_nat_coprime.mp c
  rw [g] at v
  exact big.not_ge (Nat.le_of_dvd Nat.one_pos v)

private theorem odd (c : IsCoprime x y) : ¬2 ∣ (x^2-x*y+y^2).natAbs := by
  intro d
  have l := (vanish.mpr d)
  push_cast at l
  have tab : ∀ a b : ZMod 2, a^2-a*b+b^2=0 → a=0 ∧ b=0 := by decide +kernel
  obtain ⟨a,b⟩ := tab _ _ l
  exact cop_not c (by decide : 1 < 2) (vanish.mp a) (vanish.mp b)

theorem nine {z : ℤ} (h : 3*(z:ZMod 9)=0) : 3 ∣ z.natAbs := by
  have t : (((3*z:ℤ)):ZMod 9)=0 := by push_cast; exact h
  have v := vanish.mp t
  rw [Int.natAbs_mul,show (3:ℤ).natAbs=3 by decide] at v
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) v

private theorem not_nine (c : IsCoprime x y) : ¬9 ∣ (x^2-x*y+y^2).natAbs := by
  intro d
  have l := vanish.mpr d
  push_cast at l
  have tab : ∀ a b : ZMod 9, a^2-a*b+b^2=0 → 3*a=0 ∧ 3*b=0 := by decide +kernel
  obtain ⟨a,b⟩ := tab _ _ l
  exact cop_not c (by decide : 1 < 3) (nine a) (nine b)

theorem small_cubes {i j : ℕ} (c : IsCoprime x y)
    (supp : (x^3+y^3).natAbs ∣ 2^i*3^j) : (x^3+y^3).natAbs ≤ 16 := by
  let q := x^2-x*y+y^2
  have d : q.natAbs ∣ (x^3+y^3).natAbs :=
    Int.natAbs_dvd_natAbs.mpr ⟨x+y,by dsimp [q]; ring⟩
  have odd' := (Nat.prime_two.coprime_iff_not_dvd.mpr (odd c)).symm.pow_right i
  obtain ⟨k,_,e⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
    (odd'.dvd_of_dvd_mul_left (d.trans supp))
  have small : k < 2 := by
    by_contra! h
    apply not_nine c
    rw [e]
    exact pow_dvd_pow 3 h
  have a : q.natAbs ≤ 3 := e.trans_le (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : k ≤ 1))
  have b : x^2-x*y+y^2 ≤ 3 := by dsimp [q] at a; omega
  have r : x^2 ≤ 4 := by nlinarith [sq_nonneg (x-2*y)]
  have t : y^2 ≤ 4 := by nlinarith [sq_nonneg (y-2*x)]
  have u : x.natAbs ≤ 2 := by
    have le : -2 ≤ x ∧ x ≤ 2 := by constructor <;> nlinarith
    omega
  have v : y.natAbs ≤ 2 := by
    have le : -2 ≤ y ∧ y ≤ 2 := by constructor <;> nlinarith
    omega
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_pow,Int.natAbs_pow]
  exact Nat.add_le_add (Nat.pow_le_pow_left u 3) (Nat.pow_le_pow_left v 3)

end Mordell
