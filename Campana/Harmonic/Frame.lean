/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Harmonic.Fibre
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Each pair of opposite marks gives a frame containing at most forty elements. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

section Select
variable {K : Type*} [Field K] {w t c : K} {X Y Z : ℤ}

def select (both : Bool) (x : K) := if both then flip x else x

theorem select_map {L : Type*} [Field L] (both : Bool) (σ : K →+* L) (x : K) :
    σ (select both x) = select both (σ x) := by
  cases both <;> simp [select,flip]

theorem select_avoid [CharZero K] (both : Bool) (a : t≠0) (b : t-1≠0) (d : t+1≠0) :
    select both t ≠ 0 ∧ select both t ≠ 1 ∧ select both t ≠ -1 := by
  cases both
  · change t ≠ 0 ∧ t≠1 ∧ t≠ -1
    exact ⟨a,sub_ne_zero.mp b,fun v => d (by rw [v,neg_add_cancel])⟩
  refine ⟨div_ne_zero b d,sub_ne_zero.mp ?_,fun k => ?_⟩
  · change flip t-1 ≠ 0
    rw [flip_sub d]
    exact div_ne_zero (by norm_num) d
  · change flip t= -1 at k
    have eq := flip_add d
    rw [k,neg_add_cancel] at eq
    exact div_ne_zero (mul_ne_zero (by norm_num) a) d eq.symm

theorem Point.eq_zero (e : Point X Y Z w t c) : pencil w (X:K) (Z:K) t = 0 := by
  rw [pencil,e.first,e.last]; ring

theorem Point.negate (e : Point X Y Z w t c) : Point X Y Z (-w) (-t) (-c) := by
  refine ⟨by rw [neg_sq,e.root],neg_ne_zero.mpr e.ne,?_,?_⟩
  · rw [neg_mul,← e.first]; unfold A F; ring
  · rw [neg_mul,← e.last]; unfold C H; ring

end Select

variable {X Y Z : ℤ} {w : Qbar} {r b c : Fin 10 → Qbar} {p : Nat.Primes}

theorem Fibre.frame (s : Data X Y Z) (g : Fibre w (X:Qbar) Z r) (both : Bool) (u : Qbar) :
    ∃ R : Finset Qbar, R.card ≤ 40 ∧ inverseStable u R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧ ∀ i, select both (r i) ∈ R := by
  classical
  let V := Finset.univ.image r
  let T := V ∪ V.image Neg.neg
  let S := T.image (select both)
  let R := S ∪ S.image Inv.inv
  have tmem (t : Qbar) : t ∈ T ↔ t ∈ V ∨ -t ∈ V := by
    simp [T,neg_eq_iff_eq_neg]
  have mem (t : Qbar) : t ∈ R ↔ t ∈ S ∨ t⁻¹ ∈ S := by
    simp [R,inv_eq_iff_eq_inv]
  have ins (i : Fin 10) : r i ∈ V := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have ex (t : Qbar) (ht : t ∈ T) : ∃ w c, Point X Y Z w t c := by
    rcases (tmem _).mp ht with h|h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨w,point_of_eq s g.root (g.over i)⟩
    · obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
      have a := g.over i
      rw [e] at a
      obtain ⟨c,f⟩ := point_of_eq s g.root a
      have d := f.negate
      rw [neg_neg] at d
      exact ⟨_,_,d⟩
  have stable (t : Qbar) (ht : t ∈ S) (σ : Qbar →+* Qbar) : σ t ∈ S := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨a,b,f⟩ := ex v hv
    have m := f.map σ
    rw [select_map]
    apply Finset.mem_image_of_mem
    apply (tmem _).mpr
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (m.root.trans g.root.symm) with k|k
    · rw [k] at m
      obtain ⟨i,e⟩ := g.locate m.eq_zero
      exact .inl (e ▸ ins i)
    · have h0 := m.negate
      rw [k,neg_neg] at h0
      obtain ⟨i,e⟩ := g.locate h0.eq_zero
      exact .inr (e ▸ ins i)
  have avoid (t : Qbar) (ht : t ∈ S) : t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨_,_,f⟩ := ex v hv
    obtain ⟨a,b,d,_⟩ := f.factors s
    exact select_avoid both a b d
  have bound : V.card ≤ 10 := Finset.card_image_le.trans (by simp)
  have sb : S.card ≤ 20 := Finset.card_image_le.trans ((Finset.card_union_le ..).trans
    ((Nat.add_le_add bound (Finset.card_image_le.trans bound)).trans (by decide)))
  refine ⟨R,(Finset.card_union_le ..).trans
    ((Nat.add_le_add sb (Finset.card_image_le.trans sb)).trans (by decide)),?_,?_,
    fun i => (mem _).mpr (.inl (Finset.mem_image_of_mem _ ((tmem _).mpr (.inl (ins i)))))⟩
  · intro t ht σ
    have q0 : σ t ∈ R := by
      apply (mem _).mpr
      rcases (mem _).mp ht with v|v
      · exact .inl (stable t v σ)
      exact .inr (by simpa only [map_inv₀] using stable t⁻¹ v σ)
    exact ⟨fun _ => q0,fun _ => by simpa only [mem,inv_inv,or_comm] using q0⟩
  · intro t ht
    rcases (mem t).mp ht with v|v
    · exact avoid t v
    obtain ⟨e,g,h⟩ := avoid _ v
    exact ⟨fun l => e (by rw [l,inv_zero]),fun l => g (by rw [l,inv_one]),
      fun l => h (by rw [l,inv_neg,inv_one])⟩

end Harmonic
