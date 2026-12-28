/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Cert
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Evaluation and differentiation commute with all certified operations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Polynomial

namespace Row
variable {K : Type*} [CommRing K] {w z : K} {g : Six}

def pol (w : K) (x : Row) : K[X] := x.value (C w) X

theorem pol_cons (w : K) (a : Six) (x : Row) :
    pol w (a::x) = C (a.ev w) + X * x.pol w := by
  rw [pol,value,pol,Six.ev_map]

theorem eval_pol (w z : K) (x : Row) : (x.pol w).eval z = x.value w z := by
  induction x with
  | nil => exact eval_zero
  | cons a x ih => rw [pol_cons,eval_add,eval_C,eval_mul,eval_X,ih,value]

theorem pol_rd (w : K) (x : Row) : x.rd.pol w = derivative (x.pol w) := by
  induction x with
  | nil => exact (map_zero derivative).symm
  | cons a x ih =>
    rw [rd,pol_cons,map_add,derivative_C,derivative_mul,derivative_X,one_mul,zero_add,← ih]
    unfold pol
    rw [value_plus,value,Six.ev_ofInt,Int.cast_zero,zero_add]

theorem rd_eq (w z : K) {x y : Row} (h : x.same y = true) :
    x.rd.value w z = y.rd.value w z := by
  have t : x.pol w = y.pol w := same_value h _ _
  rw [← eval_pol,← eval_pol,pol_rd,pol_rd,t]

theorem rd_sum (w z : K) (x y : Row) :
    (x.plus y).rd.value w z = x.rd.value w z + y.rd.value w z := by
  have t : (x.plus y).pol w = x.pol w + y.pol w := value_plus _ _ _ _
  rw [← eval_pol,← eval_pol,← eval_pol,pol_rd,pol_rd,pol_rd,t,map_add,eval_add]

theorem rd_mul (hw : Six.Root g w) (z : K) (x y : Row) :
    (x.times g y).rd.value w z =
      x.rd.value w z * y.value w z + x.value w z * y.rd.value w z := by
  have t : (x.times g y).pol w = x.pol w * y.pol w := value_times (hw.map C) _ _ _
  rw [← eval_pol,pol_rd,t,derivative_mul,← pol_rd,← pol_rd,eval_add,eval_mul,eval_mul,
    eval_pol,eval_pol,eval_pol,eval_pol]

theorem rd_pow (hw : Six.Root g w) (z : K) (x : Row) (n : ℕ) :
    (x.raised g n).rd.value w z = n*(x.value w z)^(n-1)*x.rd.value w z := by
  have t : (x.raised g n).pol w = x.pol w ^ n := value_raised (hw.map C) _ _ _
  rw [← eval_pol,pol_rd,t,derivative_pow,← pol_rd,eval_mul,eval_mul,eval_C,eval_pow,eval_pol,eval_pol]

theorem rd_scalar (w z : K) (a : Six) : (scalar a).rd.value w z = 0 := by
  simp [rd,scalar,value,plus,Six.ev_ofInt]

theorem rd_variable (w z : K) : variableRow.rd.value w z = 1 := by
  simp [rd,variableRow,value,plus,Six.add,Six.ev,Six.ofInt]

theorem rd_minusOne (w z : K) : minusOne.rd.value w z = 1 := by
  simp [rd,minusOne,value,plus,Six.add,Six.ev,Six.ofInt]

end Row

end Atlas
