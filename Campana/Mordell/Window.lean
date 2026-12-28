/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Mordell.Tables
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! A small linear factor cannot absorb the prescribed prime power. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Mordell
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {x y T D u v a b c : ℤ}

structure Window (p : ℕ) (y T : ℤ) : Prop where
  prime : p.Prime
  depth : p^72 ∣ T.natAbs
  nz : T ≠ 0
  unit : ¬ (p:ℤ) ∣ y
  size : y < (2^86:ℤ)^2
  evenSize : p = 2 → y < (2^70:ℤ)^2

namespace Window
variable {p : ℕ} (h : Window p y T)
include h

theorem short (hu : u^2 ≤ y) :
    (-(2^86:ℤ) < u ∧ u < 2^86) ∧ (p=2 → -(2^70:ℤ) < u ∧ u < 2^70) :=
  ⟨abs_lt.mp (abs_lt_of_sq_lt_sq (hu.trans_lt h.size) (by positivity)),
    fun e => abs_lt.mp (abs_lt_of_sq_lt_sq (hu.trans_lt (h.evenSize e)) (by positivity))⟩

theorem cofactor {l q : ℤ} {k : ℕ} (k4 : k ≤ 4) (nb : b ≠ 0)
    (sl : l.natAbs < p^(73-k)) (e : l*q = T*b^3) :
    (q:ZMod (p^k)) = 0 := by
  have prod : l*q ≠ 0 := e.symm ▸ mul_ne_zero h.nz (pow_ne_zero _ nb)
  have pl := Int.natAbs_ne_zero.mpr (left_ne_zero_of_mul prod)
  have pq := Int.natAbs_ne_zero.mpr (right_ne_zero_of_mul prod)
  have v : p^72 ∣ l.natAbs*q.natAbs := by
    rw [← Int.natAbs_mul,e,Int.natAbs_mul]
    exact dvd_mul_of_dvd_left h.depth _
  have f := (h.prime.pow_dvd_iff_le_factorization (mul_ne_zero pl pq)).mp v
  rw [Nat.factorization_mul pl pq,Finsupp.add_apply] at f
  have g : l.natAbs.factorization p < 73-k := by
    by_contra! a
    have d := (h.prime.pow_dvd_iff_le_factorization pl).mpr a
    exact sl.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero pl) d)
  exact vanish.mpr ((h.prime.pow_dvd_iff_le_factorization pq).mpr (by omega))

end Window

end Mordell
