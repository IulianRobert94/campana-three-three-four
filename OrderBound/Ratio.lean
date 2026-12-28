/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import OrderBound.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! A direct two-point comparison on the rational ratio of the two cube-full entries. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace OrderBound
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

namespace Ratio
open Real
variable {X Y Z : ℤ} {p : Nat.Primes}

def unit (X Y : ℤ) := -(X:Qbar)/Y

private theorem score_lower : 0.7363 ≤ score (7/4) (hex.weightLog true) 1 (141/142) := by
  simp [score,weightLog]
  beal_num

theorem unit_jet {W : ℤ} (h : W ≠ 0) (v : ν p W = 0) :
    JExact (W : PadicAlgCl p.val) 0 (0-0) := by
  have a := (exact_int p h).val
  rw [v] at a
  exact ((JBound.intCast _).exact a).mono (by norm_num)

theorem local_gain (s : Problem X Y Z) (p : Nat.Primes) :
    hex.Local p (7/4) (-(X:PadicAlgCl p.val)/Y) (0.7363*ν p Z - γ p/2) ∧
    hex.padMin (-(X:PadicAlgCl p.val)) Y = 0 := by
  have x := exact_int p s.hx
  have y := exact_int p s.hy
  have prim : ν p X = 0 ∨ ν p Y = 0 := by
    rcases s.orderX p with a|a
    · exact .inl a
    · exact .inr (s.toData.unit_right p (by linarith))
  refine ⟨?_,?_⟩
  · rcases s.orderZ p with hz|hz
    · rw [hz, mul_zero,zero_sub]
      by_cases small : ν p X = 0 ∧ ν p Y = 0
      · have d := (unit_jet s.hx small.1).neg.div_loss (unit_jet s.hy small.2)
        apply Local.inactive d (by norm_num)
        by_cases h3 : p.val = 3 <;> norm_num [vd,wild,n,γ,h3]
      have big : 3 ≤ |ν p X - ν p Y| := by
        rcases s.orderX p with a|a <;> rcases s.swap.orderX p with b|b
        · exact (small ⟨a,b⟩).elim
        · linarith [neg_le_abs (ν p X-ν p Y)]
        · linarith [le_abs_self (ν p X-ν p Y)]
        · rcases prim with u|u <;> linarith
      apply Local.inactive (x.neg.div_loss y) (by norm_num)
      by_cases h3 : p.val = 3 <;> norm_num [vd,wild,n,γ,h3] <;> linarith
    have q₀ := (s.zunit p (by linarith)).2
    have d := (exact_int p s.hz).neg.div_loss y
    have e : -(Z:PadicAlgCl p.val)/Y = -(X:PadicAlgCl p.val)/Y-1 := by
      have hy : (Y:PadicAlgCl p.val) ≠ 0 := by exact_mod_cast s.hy
      rw [← s.sum,Int.cast_add]
      field_simp
      ring
    rw [e,q₀,sub_zero] at d
    apply Local.scaled true (ν p Z-2*γ p) (141/142) 0.7363 d.bound _ _
      (by norm_num) (by norm_num) _ _ score_lower
    all_goals by_cases h3 : p.val = 3 <;> norm_num [vd,vf,depth,wild,n,γ,h3] <;> linarith
  · rw [padMin,x.val.neg.padVal,y.val.padVal]
    have a := nonneg p X
    have b := nonneg p Y
    rcases prim with e|e
    · rw [e,min_eq_left b,mul_zero]
    · rw [e,min_eq_right a,mul_zero]

theorem envelope (s : Problem X Y Z) (w : Qbar) :
    ∃ R : Finset Qbar, R.card ≤ 2 ∧ inverseStable w R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧ unit X Y ∈ R := by
  classical
  let a := unit X Y
  let R : Finset Qbar := {a,a⁻¹}
  have mem (z : Qbar) : z ∈ R ↔ z = a ∨ z = a⁻¹ := by simp [R]
  have ok : a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1 := by
    have nx : (X:Qbar) ≠ 0 := by exact_mod_cast s.hx
    have ny : (Y:Qbar) ≠ 0 := by exact_mod_cast s.hy
    have nz : (Z:Qbar) ≠ 0 := by exact_mod_cast s.hz
    have eq : (X:Qbar) + Y = Z := by exact_mod_cast s.sum
    have ne : (X:Qbar) ≠ Y := by exact_mod_cast s.distinct
    unfold a unit
    exact ⟨div_ne_zero (neg_ne_zero.mpr nx) ny,fun e =>
      nz (by linear_combination -eq - (div_eq_iff ny).mp e),fun e =>
      ne (by linear_combination -(div_eq_iff ny).mp e)⟩
  refine ⟨R,(Finset.card_insert_le ..).trans (by simp),?_,?_,(mem _).mpr (.inl rfl)⟩
  · intro t h σ
    have eq : σ a = a := by simp [a,unit]
    rcases (mem _).mp h with d|d <;> subst t <;> simp [mem,eq]
  · intro t h
    rcases (mem _).mp h with d|d
    · rw [d]; exact ok
    · rw [d]; exact ⟨by simpa using ok.1,by simpa using ok.2.1,fun j =>
        ok.2.2 (by simpa using congrArg Inv.inv j)⟩

end Ratio
end OrderBound
