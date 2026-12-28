/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Fibre
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! All conjugate fibres and their inverses fit in one finite stable set. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Polynomial

variable {r : Cover} {X Y Z : ℤ} {w : Qbar} {t : Fin (2*r.s.n) → Qbar}

theorem Fibre.frame (d : Data X Y Z) (f : Fibre r w (X:Qbar) Z t) (u : Qbar) :
    ∃ R : Finset Qbar, R.card ≤ 576 ∧ inverseStable u R ∧
      (∀ a ∈ R, a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1) ∧ ∀ i, t i ∈ R := by
  classical
  have hx : (X:Qbar) ≠ 0 := by exact_mod_cast d.hx
  have hz : (Z:Qbar) ≠ 0 := by exact_mod_cast d.hz
  let W := (r.s.g.gen Qbar).roots.toFinset
  let T (b : Qbar) := (pen r.front b (X:Qbar) Z).roots.toFinset
  let S := W.biUnion T
  let R := S ∪ S.image Inv.inv
  have wmem (b : Qbar) : b ∈ W ↔ r.s.g.Root b := by
    unfold W
    rw [Multiset.mem_toFinset,mem_roots (r.s.g.gen_ne Qbar),Six.is_root]
  have tmem (b a : Qbar) (h : r.s.g.Root b) :
      a ∈ T b ↔ pencil r.front b (X:Qbar) Z a = 0 := by
    unfold T
    rw [Multiset.mem_toFinset,mem_roots (f.ok.ne h hx hz),IsRoot,eval_pen]
  have ex (a : Qbar) (ha : a ∈ S) : ∃ b c, Point r.s r.front X Y Z b a c := by
    obtain ⟨b,hb,h⟩ := Finset.mem_biUnion.mp ha
    have root := (wmem b).mp hb
    exact ⟨b,point_of_eq f.ok.shape f.ok.front d root ((tmem b a root).mp h)⟩
  have stable (a : Qbar) (ha : a ∈ S) (σ : Qbar →+* Qbar) : σ a ∈ S := by
    obtain ⟨b,c,h⟩ := ex a ha
    have v := h.map σ
    refine Finset.mem_biUnion.mpr ⟨_,(wmem _).mpr v.root,(tmem _ _ v.root).mpr ?_⟩
    rw [pencil,v.first,v.last]
    ring
  have avoid (a : Qbar) (ha : a ∈ S) : a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1 := by
    obtain ⟨b,c,h⟩ := ex a ha
    obtain ⟨v,i,j,_⟩ := h.factors d
    exact ⟨v,sub_ne_zero.mp i,fun e => j (by rw [e,neg_add_cancel])⟩
  have mem (a : Qbar) : a ∈ R ↔ a ∈ S ∨ a⁻¹ ∈ S := by
    simp [R,inv_eq_iff_eq_inv]
  have card : W.card ≤ 6 := by
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (r.s.g.degree_gen Qbar).le)
  have size : S.card ≤ 288 := by
    calc
      _ ≤ ∑ b ∈ W, (T b).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ W, 2*r.s.n := Finset.sum_le_sum fun b hb =>
        (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
          (f.ok.degree ((wmem b).mp hb) hx hz).le)
      _ ≤ 288 := by
        rw [Finset.sum_const,smul_eq_mul]
        exact (Nat.mul_le_mul card (Nat.mul_le_mul_left 2 f.ok.shape.deg.2)).trans (by decide)
  refine ⟨R,(Finset.card_union_le ..).trans
    ((Nat.add_le_add size (Finset.card_image_le.trans size)).trans (by decide)),?_,?_,?_⟩
  · intro a ha σ
    have q0 : σ a ∈ R := by
      rw [mem]
      rcases (mem a).mp ha with v|v
      · exact .inl (stable a v σ)
      · exact .inr (by simpa only [map_inv₀] using stable a⁻¹ v σ)
    exact ⟨fun _ => q0,fun _ => by simpa only [mem,inv_inv,or_comm] using q0⟩
  · intro a ha
    rcases (mem a).mp ha with v|v
    · exact avoid a v
    obtain ⟨e,g,h⟩ := avoid _ v
    exact ⟨fun l => e (by rw [l,inv_zero]),fun l => g (by rw [l,inv_one]),
      fun l => h (by rw [l,inv_neg,inv_one])⟩
  · intro i
    exact (mem _).mpr (.inl (Finset.mem_biUnion.mpr
      ⟨w,(wmem _).mpr f.root,(tmem w _ f.root).mpr (f.over i)⟩))

end Atlas
