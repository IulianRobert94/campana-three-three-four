/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Harmonic.Flags
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The complete ten-point fibre, with multiplicities. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {K : Type*} [Field K] {w x z : K}

def leading (w : K) := -(w*4^4)

theorem leading_ne [CharZero K] (hw : w^2= -2) : leading w ≠ 0 := by
  have n : w ≠ 0 := by intro e; rw [e] at hw; norm_num at hw
  exact neg_ne_zero.mpr (mul_ne_zero n (by norm_num))

structure Fibre (w x z : K) (r : Fin 10 → K) : Prop where
  root : w^2 = -2
  nx : x ≠ 0
  factor (v : K) : pencil w x z v = (x * leading w) * ∏ i, (v-r i)

omit [Field K] in
private theorem list_index (s : Multiset K) (h : s.card=10) :
    ∃ r : Fin 10 → K, s = ↑(List.ofFn r) := by
  suffices ∀ (n : ℕ), s.card=n → ∃ r : Fin n → K, s = ↑(List.ofFn r) from this 10 h
  rintro _ rfl
  have e : s.card = s.toList.length := (Multiset.length_toList s).symm
  rw [e]
  exact ⟨s.toList.get,by rw [List.ofFn_get,Multiset.coe_toList]⟩

def poly (w x z : K) : Polynomial K :=
  pencil (Polynomial.C w) (Polynomial.C x) (Polynomial.C z) Polynomial.X

set_option maxHeartbeats 4400000 in
theorem top (w x z : K) :
    (poly w x z).natDegree ≤ 10 ∧ (poly w x z).coeff 10 = x*leading w := by
  unfold poly pencil A C F H leading
  constructor
  · compute_degree!
  · compute_degree!

theorem ten [IsAlgClosed K] [CharZero K] (hw : w^2= -2) (hx : x ≠ 0) (z : K) :
    ∃ r, Fibre w x z r := by
  have t := top w x z
  have d := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero t.1
    (by rw [t.2]; exact mul_ne_zero hx (leading_ne hw))
  have g := IsAlgClosed.splits (poly w x z)
  have f : (poly w x z).leadingCoeff = x*leading w := by
    rw [Polynomial.leadingCoeff,d,t.2]
  obtain ⟨r,hr⟩ := list_index _ (g.natDegree_eq_card_roots.symm.trans d)
  refine ⟨r,hw,hx,fun v => ?_⟩
  have h := g.eval_eq_prod_roots v
  rw [hr,f,Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn] at h
  simpa only [poly,Function.comp_apply,pencil,A,C,F,H,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_one,Polynomial.eval_ofNat] using h

namespace Fibre
variable {r : Fin 10 → K} (h : Fibre w x z r)
include h

theorem over (i : Fin 10) : pencil w x z (r i) = 0 := by
  rw [h.factor,Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _),mul_zero]

theorem locate [CharZero K] {t : K} (e : pencil w x z t = 0) : ∃ i, r i = t := by
  rw [h.factor] at e
  obtain ⟨i,_,u⟩ := Finset.prod_eq_zero_iff.mp
    ((mul_eq_zero.mp e).resolve_left (mul_ne_zero h.nx (leading_ne h.root)))
  exact ⟨i,(sub_eq_zero.mp u).symm⟩

end Fibre

end Harmonic
