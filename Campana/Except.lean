/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FixedGap.Profiles
public import OAI.NumberTheory.Beal.Numerics
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Brocard.Large
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Weak Campana conditions away from the support of an integer. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Campana
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

/-- The order at each prime outside the support of U is zero or at least k. -/
def FullAway (U k n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ p ∣ U → p ∣ n → p^k ∣ n

namespace FullAway

variable {U k j n : ℕ} {X : ℤ}

theorem of_full (f : IsKFull k n) : FullAway U k n := fun p hp _ => f p hp

theorem mono (f : FullAway U k n) (le : j ≤ k) : FullAway U j n :=
  fun p hp h d => dvd_trans (pow_dvd_pow p le) (f p hp h d)

theorem at_prime (f : FullAway U k X.natAbs) (ne : X≠0) (p : Nat.Primes) (h : ¬ p.val ∣ U) :
    ν p X = 0 ∨ (k:ℝ) ≤ ν p X := by
  by_cases d : p.val ∣ X.natAbs
  · right
    have e := (p.property.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr ne)).mp
      (f p.val p.property h d)
    unfold ν
    exact_mod_cast e
  · left
    simp [ν,Nat.factorization_eq_zero_of_not_dvd d]

theorem cost (hu : 1 ≤ U) {p : Nat.Primes} (h : p.val ∣ U) : 1 ≤ ν p U := by
  unfold ν
  rw [Int.natAbs_natCast]
  exact_mod_cast (p.property.dvd_iff_one_le_factorization (show U ≠ 0 by omega)).mp h

end FullAway

structure Orders (p : Nat.Primes) (X Y Z : ℤ) : Prop where
  left : ν p X = 0 ∨ 3 ≤ ν p X
  right : ν p Y = 0 ∨ 3 ≤ ν p Y
  high : ν p Z = 0 ∨ 4 ≤ ν p Z

structure Primitive (U : ℕ) (X Y Z : ℤ) : Prop extends Data X Y Z where
  pos : 1 ≤ U
  left : FullAway U 3 X.natAbs
  right : FullAway U 3 Y.natAbs
  high : FullAway U 4 Z.natAbs

variable {X Y Z : ℤ}

namespace Primitive
variable {U : ℕ} (s : Primitive U X Y Z)
include s

theorem swap : Primitive U Y X Z where
  hx := s.hy
  hy := s.hx
  hz := s.hz
  sum := (add_comm Y X).trans s.sum
  primitive p := by
    rcases s.primitive p with k|k
    · by_cases y : ν p Y = 0
      · exact .inl y
      have u := (exact_int p s.hx).val.add_of_lt (exact_int p s.hy).val.bound
        (by rw [k]; exact (nonneg p Y).lt_of_ne (Ne.symm y) : ν p X < ν p Y)
      rw [← Int.cast_add,s.sum] at u
      exact .inr ((exact_int p s.hz).val.unique u |>.trans k)
    · exact .inr k
  pos := s.pos
  left := s.right
  right := s.left
  high := s.high

theorem regular (p : Nat.Primes) (hp : ¬ p.val ∣ U) : Orders p X Y Z := by
  refine ⟨?_,?_,?_⟩
  · simpa only [Nat.cast_ofNat] using s.left.at_prime s.hx p hp
  · simpa only [Nat.cast_ofNat] using s.right.at_prime s.hy p hp
  · simpa only [Nat.cast_ofNat] using s.high.at_prime s.hz p hp

end Primitive

theorem prim_xy (s : Data X Y Z) (p : Nat.Primes) : ν p X = 0 ∨ ν p Y = 0 := by
  by_cases x : ν p X = 0
  · exact .inl x
  have z := (s.primitive p).resolve_left x
  have u := (exact_int p s.hz).val.add_of_lt (exact_int p s.hx).val.neg.bound
    (by rw [z]; exact (nonneg p X).lt_of_ne (Ne.symm x) : ν p Z < ν p X)
  rw [← Int.cast_neg,← Int.cast_add,show Z + -X = Y by have := s.sum; omega] at u
  exact .inr ((exact_int p s.hy).val.unique u |>.trans z)

end Campana
