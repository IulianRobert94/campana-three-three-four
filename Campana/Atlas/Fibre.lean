/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Degree
public import Campana.Atlas.Place
public import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Every algebraic parameter gives a full factorization, with multiplicities, after the square substitution. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Polynomial

variable {K : Type*} [Field K] {w x z : K} {r : Cover}

def Six.gen (g : Six) (K : Type*) [Field K] : K[X] := X^6 - g.ev X

theorem Six.degree_gen (g : Six) (K : Type*) [Field K] : (g.gen K).natDegree = 6 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold gen ev
    compute_degree!
  · have c : (g.gen K).coeff 6 = 1 := by
      unfold gen ev
      compute_degree!
    rw [c]; exact one_ne_zero

theorem Six.gen_ne (g : Six) (K : Type*) [Field K] : g.gen K ≠ 0 := by
  intro e
  have a := g.degree_gen K
  rw [e,natDegree_zero] at a
  omega

theorem Six.is_root (g : Six) (w : K) : (g.gen K).IsRoot w ↔ g.Root w := by
  rw [IsRoot,gen,eval_sub,eval_pow,eval_X,sub_eq_zero]
  have h := Six.ev_map (evalRingHom w) g X
  change eval w (g.ev X) = g.ev (eval w X) at h
  rw [h,eval_X,Six.Root]

theorem Six.exists_root (g : Six) (K : Type*) [Field K] [IsAlgClosed K] :
    ∃ w : K, g.Root w := by
  have h : 0 < (g.gen K).natDegree := by rw [g.degree_gen]; decide
  obtain ⟨w,a⟩ := IsAlgClosed.exists_root (g.gen K) (natDegree_pos_iff_degree_pos.mp h).ne'
  exact ⟨w,(g.is_root w).mp a⟩

structure Fibre (r : Cover) (w x z : K) (t : Fin (2*r.s.n) → K) : Prop where
  ok : Good r
  root : r.s.g.Root w
  factor (v : K) : pencil r.front w x z v =
    (pen r.front w x z).leadingCoeff * ∏ i, (v-t i)

omit [Field K] in
private theorem list_index (s : Multiset K) (n : ℕ) (h : s.card=n) :
    ∃ t : Fin n → K, s = ↑(List.ofFn t) := by
  subst n
  have e : s.card = s.toList.length := (Multiset.length_toList s).symm
  rw [e]
  exact ⟨s.toList.get,by rw [List.ofFn_get,Multiset.coe_toList]⟩

theorem Good.ne [CharZero K] (hr : Good r) (hw : r.s.g.Root w) (hx : x ≠ 0) (hz : z ≠ 0) :
    pen r.front w x z ≠ 0 := by
  intro e
  have a := hr.degree hw hx hz
  rw [e,natDegree_zero] at a
  exact hr.shape.positive.ne a

theorem Good.fibre [IsAlgClosed K] [CharZero K] (hr : Good r)
    (hw : r.s.g.Root w) (hx : x ≠ 0) (hz : z ≠ 0) :
    ∃ t, Fibre r w x z t := by
  have g := IsAlgClosed.splits (pen r.front w x z)
  obtain ⟨t,ht⟩ := list_index _ _ (g.natDegree_eq_card_roots.symm.trans (hr.degree hw hx hz))
  refine ⟨t,hr,hw,fun v => ?_⟩
  have h := g.eval_eq_prod_roots v
  rw [ht,Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn,eval_pen] at h
  exact h

theorem Fibre.over {t : Fin (2*r.s.n) → K} (h : Fibre r w x z t) (i : Fin (2*r.s.n)) :
    pencil r.front w x z (t i) = 0 := by
  rw [h.factor,Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _),mul_zero]

end Atlas
