/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Quarter.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Galois closure with at most eight points, including the inverse points. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Quarter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

abbrev Idx := Bool × Bool

structure RootsOf {K : Type*} [Field K] (X Z : ℤ) (u v : K) : Prop where
  add : u^2+v^2 = 1
  product : 4*u^2*v^2 = (X:K)/Z

def orientPair {K : Type*} [Neg K] (u v : K) (i : Idx) :=
  if i.1 then (if i.2 then u else -u) else (if i.2 then v else -v)


variable {K L : Type*} [Field K] [Field L] {X Y Z : ℤ} {u v : K}

theorem roots_exist (X Z : ℤ) : ∃ u v : Qbar, RootsOf X Z u v := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (1-(X:Qbar)/Z) (by decide : 0 < 2)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq ((1-w)/2) (by decide : 0 < 2)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq ((1+w)/2) (by decide : 0 < 2)
  refine ⟨a,b,by constructor <;> rw [ha,hb] <;> first | ring1 | linear_combination -hw⟩

namespace RootsOf

variable (f : RootsOf X Z u v)
include f

theorem flip : RootsOf X Z v u := by
  constructor
  · rw [add_comm]; exact f.add
  · rw [mul_right_comm]; exact f.product

theorem map (σ : K →+* L) : RootsOf X Z (σ u) (σ v) := by
  constructor
  · rw [← map_pow,← map_pow,← map_add,f.add,map_one]
  · have h := congrArg σ f.product
    simpa only [map_mul,map_pow,map_ofNat,map_intCast,map_div₀] using h


theorem enter [CharZero K] (h : Data X Y Z) :
    Lift X Y Z (1-2*u^2) := by
  have sm : (X:K)+Y = Z := by exact_mod_cast h.sum
  have nz : (Z:K) ≠ 0 := by exact_mod_cast h.hz
  apply h.lift
  have e : (X:K)/Z+Y/Z=1 := by rw [← add_div,sm,div_self nz]
  linear_combination 4*u^2*f.add - f.product - e

theorem equation : 4*u^2*(1-u^2) = (X:K)/Z := by
  rw [show 1-u^2 = v^2 by linear_combination -f.add,f.product]

theorem each (i : Idx) :
    4*(orientPair u v i)^2*(1-(orientPair u v i)^2) = (X:K)/Z := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> simp only [orientPair,Bool.false_eq_true,↓reduceIte,neg_sq] <;>
    first | exact f.equation | exact f.flip.equation

theorem classify [CharZero K] (z : K) (h : 4*z^2*(1-z^2) = (X:K)/Z) :
    z = u ∨ z = -u ∨ z = v ∨ z = -v := by
  have p : (z^2-u^2)*(z^2-v^2) = 0 := by
    have e : (4:K)*(z^2-u^2)*(z^2-v^2) = 0 := by
      linear_combination -h+f.product-4*z^2*f.add
    rw [mul_assoc] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  rcases mul_eq_zero.mp p with z|z
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp z) with q|q
    · exact .inl q
    · exact .inr (.inl q)
  · exact .inr (.inr (sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp z)))

end RootsOf

variable {a b : Qbar}

theorem enclosure (h : Data X Y Z) (f : RootsOf X Z a b) (w : Qbar) :
    ∃ R : Finset Qbar, R.card ≤ 8 ∧ inverseStable w R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧ ∀ i, orientPair a b i ∈ R := by
  classical
  let S := Finset.univ.image (orientPair a b)
  have belong (i : Idx) : orientPair a b i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have closed (t : Qbar) (ht : t ∈ S) (σ : Qbar →+* Qbar) : σ t ∈ S := by
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp ht
    have d := congrArg σ (f.each i)
    rw [e] at d
    simp only [map_mul,map_sub,map_one,map_ofNat,map_pow,map_intCast,map_div₀] at d
    rcases f.classify _ d with hv|hv|hv|hv
    · rw [hv]; exact belong (true,true)
    · rw [hv]; exact belong (true,false)
    · rw [hv]; exact belong (false,true)
    · rw [hv]; exact belong (false,false)
  have safe (t : Qbar) (ht : t ∈ S) : t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    have nz : 4*(orientPair a b i)^2*(1-(orientPair a b i)^2) ≠ 0 := by
      rw [f.each]; exact div_ne_zero (by exact_mod_cast h.hx) (by exact_mod_cast h.hz)
    exact ⟨fun a => nz (by simp [a]),fun a => nz (by simp [a]),fun a => nz (by simp [a])⟩
  let R := S ∪ S.image Inv.inv
  have mem (t : Qbar) : t ∈ R ↔ t ∈ S ∨ t⁻¹ ∈ S := by simp [R,inv_eq_iff_eq_inv]
  have size : S.card ≤ 4 := Finset.card_image_le.trans (by simp [Idx])
  refine ⟨R,(Finset.card_union_le ..).trans
    ((Nat.add_le_add size (Finset.card_image_le.trans size)).trans (by decide)),?_,?_,
    fun i => (mem _).mpr (.inl (belong i))⟩
  · intro t ht σ
    have a : σ t ∈ R := by
      rcases (mem _).mp ht with a|a
      · exact (mem _).mpr (.inl (closed _ a σ))
      · exact (mem _).mpr (.inr (by rw [← map_inv₀]; exact closed _ a σ))
    exact ⟨fun _ => a,fun _ => by simpa only [mem,inv_inv,or_comm] using a⟩
  · intro t ht
    rcases (mem _).mp ht with a|a
    · exact safe _ a
    · obtain ⟨n₀,n₁,n₂⟩ := safe _ a
      exact ⟨by simpa using n₀,by simpa using n₁,fun j => n₂ (by simp [j])⟩

end Quarter
