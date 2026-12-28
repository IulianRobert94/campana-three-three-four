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

/-! Signed primitive sums with high order on one distinguished entry. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace OrderBound
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

/-- The order on the signed sum is at least 145. The order may vary with the prime. -/
structure Problem (X Y Z : ℤ) : Prop extends Data X Y Z where
  left : IsKFull 3 X.natAbs
  right : IsKFull 3 Y.natAbs
  high : IsKFull 145 Z.natAbs
  nonunit : 1 < Z.natAbs

namespace Problem
variable {X Y Z : ℤ} (h : Problem X Y Z)
include h

theorem swap : Problem Y X Z where
  hx := h.hy
  hy := h.hx
  hz := h.hz
  sum := (add_comm Y X).trans h.sum
  primitive p := by
    rcases h.primitive p with k|k
    · by_cases y : ν p Y = 0
      · exact .inl y
      have u := (exact_int p h.hx).val.add_of_lt (exact_int p h.hy).val.bound
        (by rw [k]; exact (nonneg p Y).lt_of_ne (Ne.symm y) : ν p X < ν p Y)
      rw [← Int.cast_add,h.sum] at u
      exact .inr ((exact_int p h.hz).val.unique u |>.trans k)
    · exact .inr k
  left := h.right
  right := h.left
  high := h.high
  nonunit := h.nonunit

theorem orderX (p : Nat.Primes) : ν p X = 0 ∨ 3 ≤ ν p X := by
  simpa only [Nat.cast_ofNat] using order h.hx h.left p

theorem orderZ (p : Nat.Primes) : ν p Z = 0 ∨ 145 ≤ ν p Z := by
  simpa only [Nat.cast_ofNat] using order h.hz h.high p

theorem zunit (p : Nat.Primes) (z : ν p Z ≠ 0) : ν p X = 0 ∧ ν p Y = 0 :=
  ⟨(h.primitive p).resolve_right z,(h.swap.primitive p).resolve_right z⟩

theorem minPower {p : ℕ} (a : p.Prime) (d : p ∣ Z.natAbs) : p^145 ≤ Z.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr h.hz) (h.high p a d)

theorem base : 2^145 ≤ Z.natAbs := by
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd h.nonunit.ne'
  exact (Nat.pow_le_pow_left hp.two_le 145).trans (h.minPower hp d)

theorem base_odd (o : ¬2 ∣ Z.natAbs) : 3^145 ≤ Z.natAbs := by
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd h.nonunit.ne'
  have nz : p ≠ 2 := by rintro rfl; exact o d
  have two := hp.two_le
  exact (Nat.pow_le_pow_left (by omega) 145).trans (h.minPower hp d)

theorem distinct : X ≠ Y := by
  intro e
  have s := h.sum
  rw [← e,← two_mul] at s
  have a : Z.natAbs = 2*X.natAbs := by rw [←s,Int.natAbs_mul]; rfl
  by_cases v : X.natAbs = 1
  · have := h.base
    omega
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd v
  have f : p ∣ Z.natAbs := by rw [a]; exact dvd_mul_of_dvd_right d _
  have hx := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr h.hx)).mp
    (by simpa only [pow_one] using d : p^1 ∣ X.natAbs)
  have hz := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr h.hz)).mp
    (by simpa only [pow_one] using f : p^1 ∣ Z.natAbs)
  have hh := h.primitive ⟨p,hp⟩
  simp [ν] at hh
  omega

end Problem
end OrderBound
