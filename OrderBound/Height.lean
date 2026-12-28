/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import OrderBound.Arch
public import OrderBound.Core
public import OrderBound.Sep
import OAI.NumberTheory.Beal.Cyclic.Shape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! A comparison on just four roots and their inverses. The negative cap is important here. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace OrderBound
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Real
variable {X Y Z : ℤ}

private theorem frame (s : Problem X Y Z) {r : Fin 4 → Qbar}
    (f : Four (branch Qbar X Z) r) (w : Qbar) :
    ∃ R : Finset Qbar, R.card ≤ 8 ∧ inverseStable w R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧ ∀ i, r i ∈ R := by
  classical
  let S := Finset.univ.image r
  have spec (z : Qbar) : z ∈ S ↔ Fiber (branch Qbar X Z) z :=
    ⟨fun h => by obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h; exact f.fiber _,f.locate⟩
  have closed (t : Qbar) (ht : t ∈ S) (σ : Qbar →+* Qbar) : σ t ∈ S := by
    rw [spec] at ht ⊢
    have e := ht.map σ
    rw [branch_map] at e
    exact e
  have bad (t : Qbar) (ht : t ∈ S) : t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 := by
    rw [spec] at ht
    refine ⟨ht.nonzero,sub_ne_zero.mp (ht.avoid s.ne).2,fun e => ?_⟩
    apply ((ht.opposite s.branches).avoid s.swap.ne).2
    rw [e,neg_neg,sub_self]
  let R := S ∪ S.image Inv.inv
  have mem (t : Qbar) : t ∈ R ↔ t ∈ S ∨ t⁻¹ ∈ S := by simp [R,inv_eq_iff_eq_inv]
  have size : S.card ≤ 4 := Finset.card_image_le.trans (by simp)
  refine ⟨R,(Finset.card_union_le ..).trans
    ((Nat.add_le_add size (Finset.card_image_le.trans size)).trans (by decide)),?_,?_,?_⟩
  · intro t ht σ
    have a : σ t ∈ R := by
      rcases (mem _).mp ht with a|a
      · exact (mem _).mpr (.inl (closed _ a σ))
      · exact (mem _).mpr (.inr (by rw [← map_inv₀]; exact closed _ a σ))
    exact ⟨fun _ => a,fun _ => by simpa only [mem,inv_inv,or_comm] using a⟩
  · intro t ht
    rcases (mem _).mp ht with a|a
    · exact bad _ a
    · obtain ⟨ne0,ne1,ne2⟩ := bad _ a
      exact ⟨by simpa using ne0,by simpa using ne1,fun j => ne2 (by simp [j])⟩
  · intro i
    apply (mem _).mpr
    left
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

private theorem fixed_cost :
    0.14 + hex.delta + max 0 (log 12 + budget q) ≤ 2.593 := by
  unfold delta budget q
  rw [max_def]
  split_ifs <;> norm_num [Shape.e] <;> beal_num

theorem height (s : Problem X Y Z) (hi : Y.natAbs ≤ X.natAbs) :
    returnSum X Y Z / 4 ≤ 19/108*(log X.natAbs - log Z.natAbs) + 2.593 := by
  have x : 0 < (X.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr s.hx
  have z : 0 < (Z.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr s.hz
  have lr : 1024 ≤ (X.natAbs:ℝ)/Z.natAbs := by
    apply (le_div_iff₀ z).mpr
    exact_mod_cast (show 1024 * Z.natAbs ≤ X.natAbs by
      have := Ratio.separation s hi; omega)
  obtain ⟨r,f⟩ := four_exist (branch Qbar X Z)
  obtain ⟨u,hu⟩ := hex.exists_root Qbar
  obtain ⟨R,hcard,stable,avoid,mem⟩ := frame s f u
  choose a ha using fun i => IsAlgClosed.exists_pow_nat_eq (r i^5) (by decide : 0 < 24)
  have inside i : a i/(a i/r i) ∈ R := by rw [scale_ratio (ha i) (f.fiber i).nonzero]; exact mem i
  have pay := return_sum X Y Z
  have cp := cap_sum Z
  have ge := Brocard.spectral_input hex u R a (fun i => a i/r i)
    q (0.14 + 19/108*log ((X.natAbs:ℝ)/Z.natAbs)) (fun p => localSum X Y Z p / 4) (cap Z)
    hu stable avoid inside (by norm_num [q]) pay.fin cp.fin
    (fun i σ => bound_at (f.fiber i) (ha i) σ lr) (packet s f ha)
    (by
      rw [cp.eq]
      have h := log_nonneg (show 1 ≤ (X.natAbs:ℝ)/Z.natAbs by linarith)
      linarith only [h,Ratio.log_base s,log_two_gt_d9])
  have rc : 0 < R.card := Finset.card_pos.mpr ⟨_,mem 0⟩
  have up : log ((hex.n:ℝ)*R.card/2) ≤ log 12 := by
    apply log_le_log
    · have hp := hex.n_pos
      positivity
    · have bound : (R.card:ℝ) ≤ 8 := by exact_mod_cast hcard
      norm_num [Shape.n]
      linarith
  have cmp := max_le_max (le_refl (0:ℝ)) (add_le_add_left up (budget q))
  rw [pay.eq,log_div x.ne' z.ne'] at ge
  linarith only [ge,cmp,fixed_cost]

end OrderBound
