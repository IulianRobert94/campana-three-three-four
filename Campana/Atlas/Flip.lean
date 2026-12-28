/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Identity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Reciprocity by padding and reversing rows of coefficients. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

namespace Row
variable {K : Type*} [Field K] {w z : K}

theorem append (w z : K) (x y : Row) :
    value w z (x++y) = x.value w z + z^x.length * y.value w z := by
  induction x with
  | nil => simp [value]
  | cons a x ih =>
    rw [List.cons_append,value,ih,List.length_cons,value,pow_succ]
    ring

theorem zeros (w z : K) (n : ℕ) :
    value w z (List.replicate n (Six.ofInt 0)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,value,ih,Six.ev_ofInt,Int.cast_zero,mul_zero,add_zero]

theorem rev_aux (x : Row) (w : K) (hz : z ≠ 0) :
    value w z⁻¹ x.reverse*z^x.length = z*x.value w z := by
  induction x with
  | nil => simp [value]
  | cons a x ih =>
    rw [List.reverse_cons,append,List.length_reverse,List.length_cons,pow_succ,
      show value w z⁻¹ [a] = a.ev w by simp [value],value,inv_pow]
    have k := pow_ne_zero x.length hz
    rw [add_mul,← mul_assoc,ih,
      show ((z^x.length)⁻¹*a.ev w)*(z^x.length*z) = a.ev w*z by field_simp]
    ring

theorem flip_value (x : Row) (n : ℕ) (h : x.length ≤ n+1) (w : K) (hz : z ≠ 0) :
    (x.flip n).value w z⁻¹ = x.value w z/z^n := by
  have a := rev_aux (x ++ List.replicate (n+1-x.length) (Six.ofInt 0)) w hz
  rw [append,zeros,mul_zero,add_zero,List.length_append,List.length_replicate,
    Nat.add_sub_of_le h,pow_succ] at a
  rw [eq_div_iff (pow_ne_zero _ hz),flip]
  apply mul_right_cancel₀ hz
  rw [mul_assoc,a,mul_comm]

end Row

end Atlas
