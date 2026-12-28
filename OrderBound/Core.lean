/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import OrderBound.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The actual integer left after taking the largest cube divisor. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace OrderBound
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Real

def remainder (n : ℕ) := Finsupp.mapRange (fun m : ℕ => m%3) (by decide) n.factorization

def residual (n : ℕ) := (remainder n).prod (fun p e => p^e)

theorem remainder_le (n : ℕ) : remainder n ≤ n.factorization := by
  intro p
  simp only [remainder,Finsupp.mapRange_apply]
  omega

theorem residual_pos {n : ℕ} (h : 0 < n) : 0 < residual n :=
  Nat.pos_of_dvd_of_pos (Nat.prod_pow_dvd_of_le_factorization (remainder_le n)) h

theorem residual_ord (n p : ℕ) : (residual n).factorization p = n.factorization p % 3 := by
  rw [residual,Nat.factorization_prod_pow_eq_self_of_le_factorization (remainder_le n),
    remainder,Finsupp.mapRange_apply]

theorem split_cube {n : ℕ} (h : 0 < n) : ∃ t : ℕ, n = residual n*t^3 := by
  let f := Finsupp.mapRange (fun m : ℕ => m / 3) (by decide) n.factorization
  have le : f ≤ n.factorization := by
    intro p
    simp only [f,Finsupp.mapRange_apply]
    omega
  let t := f.prod (fun p e => p^e)
  have ht : 0 < t := Nat.pos_of_dvd_of_pos (Nat.prod_pow_dvd_of_le_factorization le) h
  have hr := residual_pos h
  refine ⟨t,Nat.eq_of_factorization_eq h.ne' (by positivity) ?_⟩
  intro p
  have te : t.factorization = f := Nat.factorization_prod_pow_eq_self_of_le_factorization le
  rw [Nat.factorization_mul hr.ne' (by positivity),Nat.factorization_pow,te,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,residual_ord]
  simp only [f,Finsupp.mapRange_apply]
  omega

theorem rem_sum (W : ℤ) :
    HasPrimeSum (fun p => rem3 p W) (log (residual W.natAbs)) := by
  apply (HasPrimeSum.factorization (residual W.natAbs)).congr
  intro p
  rw [residual_ord,rem3]

theorem cap_sum (Z : ℤ) : HasPrimeSum (cap Z) (5/36*(4*log 2-log Z.natAbs)) :=
  ((HasPrimeSum.two.const_mul 4).sub (HasPrimeSum.factorization Z.natAbs)).const_mul (5/36)

def returnSum (X Y Z : ℤ) :=
  0.54982*log X.natAbs + 0.25070*log Y.natAbs +
    0.09*(log (residual X.natAbs) + log (residual Y.natAbs)) -
    2/3*log Z.natAbs - feeTwo Z*log 2 - (67/12)*log 3

theorem return_sum (X Y Z : ℤ) :
    HasPrimeSum (fun p => localSum X Y Z p / 4) (returnSum X Y Z / 4) :=
  ((((((HasPrimeSum.factorization X.natAbs).const_mul 0.54982).add
    ((HasPrimeSum.factorization Y.natAbs).const_mul 0.25070)).add
    (((rem_sum X).add (rem_sum Y)).const_mul 0.09)).sub
    ((HasPrimeSum.factorization Z.natAbs).const_mul (2/3))).sub
    (HasPrimeSum.two.const_mul (feeTwo Z))).sub
    (HasPrimeSum.three.const_mul (67/12)) |>.div_const 4

end OrderBound
