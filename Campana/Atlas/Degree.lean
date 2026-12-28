/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Point
public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The exact degree of the pencil after the square substitution. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Polynomial

variable {K : Type*} [Field K] {w x z : K} {r : Cover}

def Row.poly (u : Row) (w : K) : K[X] := u.value (C w) (X^2)

theorem Row.eval_poly (u : Row) (w t : K) : (u.poly w).eval t = u.value w (t^2) := by
  induction u with
  | nil => exact eval_zero
  | cons a u ih =>
    unfold poly at *
    rw [value,← Six.ev_map,eval_add,eval_C,eval_mul,eval_pow,eval_X,ih,value]

theorem Row.missing (u : Row) {n : ℕ} (a : u.length ≤ n) (w : K) :
    (u.lastAt n).ev w = 0 := by
  rw [lastAt,List.getElem?_eq_none a,Option.getD_none,Six.ev_ofInt,Int.cast_zero]

theorem Row.top (u : Row) {n : ℕ} (h : u.length ≤ n+1) (w : K) :
    (u.poly w).natDegree ≤ 2*n ∧ (u.poly w).coeff (2*n) = (u.lastAt n).ev w := by
  induction u generalizing n with
  | nil =>
    rw [missing _ (by simp)]
    simp [poly,value]
  | cons a u ih =>
    unfold poly
    rw [value,← Six.ev_map]
    cases n with
    | zero =>
      have l : u = [] := by simpa using h
      subst u
      simp [value,lastAt]
    | succ n =>
      have d := ih (n:=n) (by simpa only [List.length_cons,Nat.succ_le_succ_iff] using h)
      unfold poly at d
      constructor
      · apply (natDegree_add_le ..).trans
        apply max_le
        · rw [natDegree_C]; omega
        · apply natDegree_mul_le.trans
          rw [natDegree_X_pow]
          omega
      · rw [Nat.mul_succ,coeff_add,coeff_C,ite_eq_right (by omega),zero_add,coeff_X_pow_mul,d.2,
          lastAt,lastAt,List.getElem?_cons_succ]

def pen (m : Chart) (w x z : K) := C z*m.A.poly w + C x*m.C.poly w

theorem eval_pen (m : Chart) (w x z t : K) :
    (pen m w x z).eval t = pencil m w x z t := by
  rw [pen,pencil,eval_add,eval_mul,eval_mul,eval_C,eval_C,Row.eval_poly,Row.eval_poly]

theorem Good.degree [CharZero K] (hr : Good r) (hw : r.s.g.Root w) (hx : x ≠ 0) (hz : z ≠ 0) :
    (pen r.front w x z).natDegree = 2*r.s.n := by
  have a := hr.degrees
  have e := r.front.A.top (n:=r.s.n) (by omega) w
  have d := r.front.C.top (n:=r.s.n) (by omega) w
  have ne := hr.top.ne hr.shape hw
  rw [Six.ev_add] at ne
  unfold pen
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact (natDegree_add_le ..).trans (max_le
      ((natDegree_C_mul_le ..).trans e.1) ((natDegree_C_mul_le ..).trans d.1))
  rw [coeff_add,coeff_C_mul,coeff_C_mul,e.2,d.2]
  rcases a with a|a
  · rw [Row.missing _ a.2.le,mul_zero,add_zero]
    rw [Row.missing _ a.2.le,add_zero] at ne
    exact mul_ne_zero hz ne
  · rw [Row.missing _ a.1.le,mul_zero,zero_add]
    rw [Row.missing _ a.1.le,zero_add] at ne
    exact mul_ne_zero hx ne

end Atlas
