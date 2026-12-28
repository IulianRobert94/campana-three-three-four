/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Fibre
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Comparing a product at two integral points removes its leading coefficient, even if it is divisible by the prime. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {p : Nat.Primes} {n : ℕ}

private theorem product_val (s : Finset (Fin n)) (r : Fin n → PadicAlgCl p.val)
    (hr : ∀ i, r i ≠ 0) : VExact p.val (∏ i ∈ s, r i) (∑ i ∈ s, padVal (r i)) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty]; exact VExact.one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    exact (vExact_padVal (hr a)).mul ih

theorem compare_products (r : Fin n → PadicAlgCl p.val) (v w c : PadicAlgCl p.val)
    {j k : ℝ} (h : VBound p.val (w-v) 0)
    (f : VBound p.val (c*∏ i, (v-r i)) j) (fn : c*(∏ i, (v-r i)) ≠ 0)
    (g : VExact p.val (c*∏ i, (w-r i)) k) :
    j-k ≤ ∑ i, max 0 (padVal (r i-v)) := by
  have vn (i) : v-r i ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp fn).2 i (Finset.mem_univ _)
  have wn (i) : w-r i ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp g.ne).2 i (Finset.mem_univ _)
  have a := vExact_padVal (mul_ne_zero_iff.mp fn).1
  have b := (a.mul (product_val _ _ vn)).bound_iff.mp f
  have d := (a.mul (product_val _ _ wn)).unique g
  have cmp (i) : padVal (v-r i) - padVal (w-r i) ≤ max 0 (padVal (r i-v)) := by
    have e := vExact_padVal (vn i)
    have z := e.neg.padVal
    rw [neg_sub] at z
    have l : min 0 (padVal (v-r i)) ≤ padVal (w-r i) := by
      apply (vExact_padVal (wn i)).bound_iff.mp
      apply ((h.mono (min_le_left ..)).add (e.bound.mono (min_le_right ..))).congr
      ring
    rw [z]
    linarith [min_add_max 0 (padVal (v-r i))]
  have t := Finset.sum_le_sum (s:=Finset.univ) fun i _ => cmp i
  rw [Finset.sum_sub_distrib] at t
  linarith only [b,d,t]

end Atlas
