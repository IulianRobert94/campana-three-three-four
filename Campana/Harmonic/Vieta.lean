/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Harmonic.Place
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Three evaluations of the decic measure all four contacts, including the one at infinity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {X Y Z : ℤ} {w : Qbar} {r b c : Fin 10 → Qbar} {p : Nat.Primes}

private theorem product_val (s : Finset (Fin 10)) (r : Fin 10 → PadicAlgCl p.val)
    (hr : ∀ i, r i ≠ 0) : VExact p.val (∏ i ∈ s, r i) (∑ i ∈ s, padVal (r i)) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty]; exact VExact.one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    exact (vExact_padVal (hr a)).mul ih

private theorem lead_order {x : PadicAlgCl p.val} (hw : x^2= -2) :
    VExact p.val (leading x) (8.5*δ p) := by
  convert ((root_val hw).mul ((four p).pow 4)).neg using 1
  all_goals norm_num [leading]
  ring

private theorem product_sign (f : Fibre w (X:Qbar) Z r) (v : Qbar) :
    (X:Qbar)*leading w*(∏ i, (r i-v)) = pencil w X Z v := by
  rw [show (∏ i, (r i-v)) = ∏ i, (v-r i) by
    rw [show (fun i => r i-v) = (fun i => -(v-r i)) by funext i; ring,
      Finset.prod_neg,Finset.card_univ,Fintype.card_fin]; norm_num]
  exact (f.factor v).symm

theorem signed_contacts (s : Data X Y Z) (f : Fibre w (X:Qbar) Z r)
    (σ : Qbar →+* PadicAlgCl p.val) (v : Qbar) (hv : v^2=1) :
    ν p Z-8.5*δ p ≤ ∑ i, max 0 (padVal (σ (r i)-σ v)) := by
  rcases s.primitive p with k|k
  · have z := product_sign f v
    rw [pencil,C,mul_assoc w (v-1),show (v-1)*(v+1)=0 by linear_combination hv,
      mul_zero,zero_mul,mul_zero,sub_zero] at z
    have e : (X:PadicAlgCl p.val)*leading (σ w)*(∏ i, (σ (r i)-σ v)) = Z*A (σ w) (σ v) := by
      simpa only [leading,A,F,map_prod,map_mul,map_add,map_pow,map_sub,map_ofNat,
        map_intCast,map_neg] using congrArg σ z
    have hw : (σ w)^2= -2 := by rw [← map_pow,f.root,map_neg,map_ofNat]
    have vv : VBound p.val (σ v) 0 := by
      have u : (σ v)^2=1 := by rw [← map_pow,hv,map_one]
      have vn : σ v ≠ 0 := fun h => by rw [h] at u; norm_num at u
      have a := (vExact_padVal vn).pow 2
      rw [u,Nat.cast_ofNat] at a
      exact (vExact_padVal vn).bound.mono (by linarith [a.unique VExact.one])
    have b : VBound p.val (A (σ w) (σ v)) 0 := by
      have d : evalRow (σ w) (σ v) [(0,4),(-24,0),(0,3),(16,0)] = F (σ w) (σ v) := by
        simp [evalRow,F]; ring
      rw [A,← d]
      have m := (row_integral [(0,4),(-24,0),(0,3),(16,0)] (root_int hw) vv).pow 3
      rw [mul_zero] at m
      exact Campana.vprod ((two p).bound.mono (marks p).1) m
    have ne i : σ (r i)-σ v ≠ 0 := by
      obtain ⟨_,a⟩ := point_of_eq s f.root (f.over i)
      obtain ⟨_,d,g,_⟩ := a.factors s
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hv.trans (one_pow 2).symm) with h|h
      · rw [← map_sub,h]; exact (map_ne_zero σ).mpr d
      · rw [← map_sub,h,sub_neg_eq_add]; exact (map_ne_zero σ).mpr g
    have d := (((exact_int p s.hx).val.mul (lead_order hw)).mul
      (product_val Finset.univ _ ne))
    rw [e] at d
    have u := d.bound_iff.mp ((exact_int p s.hz).val.bound.mul b)
    apply le_trans _ (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 10))) =>
      le_max_right (0:ℝ) (padVal (σ (r i)-σ v))))
    linarith
  · exact le_trans (by linarith [(marks p).1] : ν p Z-8.5*δ p ≤ 0)
      (Finset.sum_nonneg fun _ _ => le_max_left ..)

theorem product_zero (s : Data X Y Z) (f : Fibre w (X:Qbar) Z r)
    (σ : Qbar →+* PadicAlgCl p.val) :
    ν p X + ∑ i, padVal (σ (r i)) = ν p Y := by
  have y : (Y:Qbar) = Z-X := by rw [← s.sum,Int.cast_add]; ring
  have e : (X:Qbar)*(∏ i, r i) = Y := by
    apply mul_right_cancel₀ (leading_ne f.root)
    rw [mul_right_comm,show (∏ i, r i) = ∏ i, (r i-0) by simp,product_sign f,y]
    unfold pencil A F C H leading
    ring_nf
    rw [cube f.root]
    ring
  have ne i : σ (r i) ≠ 0 := by
    obtain ⟨_,a⟩ := point_of_eq s f.root (f.over i)
    exact (map_ne_zero σ).mpr (a.factors s).1
  have a := (exact_int p s.hx).val.mul (product_val Finset.univ _ ne)
  have g : (X:PadicAlgCl p.val)*(∏ i, σ (r i)) = Y := by
    simpa only [map_prod,map_mul,map_intCast] using congrArg σ e
  rw [g] at a
  exact a.unique (exact_int p s.hy).val

end Harmonic
