/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Harmonic.Vieta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The transformed contacts record separately the two coprime order-three terms. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {X Y Z : ℤ} {w : Qbar} {r b c : Fin 10 → Qbar} {p : Nat.Primes}

private theorem flip_orders {t : PadicAlgCl p.val} (a : t≠0) (b : t+1≠0) :
    -padVal t ≤ max 0 (padVal (flip t-1)) ∧ padVal t ≤ max 0 (padVal (flip t+1)) := by
  have v := vExact_padVal a
  have q := vExact_padVal b
  have n := (marks p).1
  have o : VExact p.val (1:PadicAlgCl p.val) 0 := VExact.one
  rcases lt_trichotomy (padVal t) 0 with z|z|z
  · have d := q.unique (v.add_of_lt o.bound z)
    refine ⟨le_max_of_le_right ?_,le_max_of_le_left z.le⟩
    rw [flip_sub b,((two p).neg.div q).padVal]
    linarith
  · rw [z,neg_zero]
    exact ⟨le_max_left ..,le_max_left ..⟩
  · have u := o.add_of_lt v.bound z
    rw [add_comm] at u
    have d := q.unique u
    refine ⟨le_max_of_le_left (by linarith),le_max_of_le_right ?_⟩
    rw [flip_add b,(((two p).mul v).div q).padVal]
    linarith

def mark (both : Bool) (x z : ℤ) := if both then x else z

theorem contacts (s : Data X Y Z) (f : Fibre w (X:Qbar) Z r)
    (σ : Qbar →+* PadicAlgCl p.val) (both : Bool) :
    ν p (mark both X Z) - 8.5*δ p ≤ ∑ i, max 0 (padVal (σ (select both (r i))-1)) ∧
    ν p (mark both Y Z) - 8.5*δ p ≤ ∑ i, max 0 (padVal (σ (select both (r i))+1)) := by
  cases both
  · have a := signed_contacts s f σ 1 (by norm_num)
    have b0 := signed_contacts s f σ (-1) (by norm_num)
    rw [map_one] at a
    simp only [map_neg,map_one,sub_neg_eq_add] at b0
    exact ⟨a,b0⟩
  have local_bounds (i : Fin 10) :=
    let a := (point_of_eq s f.root (f.over i)).choose_spec
    let d := (a.map σ).factors s
    flip_orders d.1 d.2.2.1
  have a := product_zero s f σ
  have n := (marks p).1
  simp only [select_map]
  simp only [mark,ite_true,select]
  constructor
  · rcases Campana.prim_xy s p with e|e
    · exact le_trans (by linarith : ν p X - 8.5*δ p ≤ 0) (Finset.sum_nonneg fun _ _ => le_max_left ..)
    apply le_trans _ (Finset.sum_le_sum (fun i _ => (local_bounds i).1))
    rw [Finset.sum_neg_distrib]
    linarith
  · rcases Campana.prim_xy s p with e|e
    · apply le_trans _ (Finset.sum_le_sum (fun i _ => (local_bounds i).2))
      linarith
    exact le_trans (by linarith : ν p Y - 8.5*δ p ≤ 0) (Finset.sum_nonneg fun _ _ => le_max_left ..)

end Harmonic
