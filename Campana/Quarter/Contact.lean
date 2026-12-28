/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Quarter.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Costs at a zero of a fourth-powerful numerator. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Quarter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {X Y Z : ℤ} {p : Nat.Primes} {u t r : PadicAlgCl p.val} {c m k d a rate : ℝ}

private theorem short_rate :
    0.697 ≤ score level (Shape.square.weightLog true) 1 (3/4) := by
  simp [level,score,weightLog]
  beal_num

private theorem long_rate :
    0.395 ≤ score level (Shape.square.weightLog false) 1 (3/4) := by
  simp [level,score,weightLog]
  beal_num

private theorem short_five :
    0.7199 ≤ score level (Shape.square.weightLog true) 1 (4/5) := by
  simp [level,score,weightLog]
  beal_num

private theorem long_five :
    0.4141 ≤ score level (Shape.square.weightLog false) 1 (4/5) := by
  simp [level,score,weightLog]
  beal_num

theorem central (hm : 4 ≤ m) (h : JExact (t^2) (m-2*δ p) (m-2*δ p-1)) :
    paid p t (-3*δ p) := by
  have up := (two p).two_le
  have d := (marks p).1
  have b := h.of_pow (twoNat p)
  rw [Nat.cast_ofNat,sub_sub] at b
  have dn : 0 ≤ (m-2*δ p)/2 := by linarith
  apply (idle (d := -(3/2)*δ p) b (by linarith) (by linarith) ?_).mono
  · rw [min_eq_right dn]
    linarith
  · rw [abs_of_nonneg dn]
    linarith

private theorem hit (hm : Tier rate m)
    (h : JExact (t-1) (m-2*δ p-δ p) (m-2*δ p-δ p-1)) :
    paid p t (rate*m-7.7*δ p) := by
  have d := (marks p).1
  have e := (two p).two_le
  have lo := hm.low
  have pos : 1 ≤ m-2*δ p-δ p := by linarith
  have vt : VExact p.val t 0 := by
    have q := (VExact.one (p:=p.val)).add_of_lt h.val.bound (by linarith)
    rwa [show 1+(t-1) = t by ring] at q
  by_cases ord : 0 ≤ m-6*δ p
  · rcases hm.level with rfl|⟨rfl,hh⟩
    · have a : Shape.square.Local p level t (2*δ p+0.697*(m-6*δ p)) := by
        apply Local.scaled true (m-6*δ p) (3/4) 0.697 (orient_flag h.bound true) _ ord
          (by norm_num) (by norm_num) _ _ short_rate
        all_goals by_cases e : p.val = 2 <;>
          norm_num [vd,vf,depth,wild,Shape.n,δ,e] at ord ⊢ <;> linarith
      have b : Shape.square.Local p level (-t) (δ p+0.395*(m-6*δ p)) := by
        apply Local.scaled false (m-6*δ p) (3/4) 0.395 (orient_flag h.bound false) _ ord
          (by norm_num) (by norm_num) _ _ long_rate
        all_goals by_cases e : p.val = 2 <;>
          norm_num [vd,vf,depth,wild,Shape.n,δ,e] at ord ⊢ <;> linarith
      refine ⟨_,_,a,b,?_⟩
      rw [pad_exact vt,pad_exact vt.neg,min_self]
      linarith
    · have a : Shape.square.Local p level t (2*δ p+0.7199*(m-6*δ p)) := by
        apply Local.scaled true (m-6*δ p) (4/5) 0.7199 (orient_flag h.bound true) _ ord
          (by norm_num) (by norm_num) _ _ short_five
        all_goals by_cases e : p.val = 2 <;>
          norm_num [vd,vf,depth,wild,Shape.n,δ,e] at ord ⊢ <;> linarith
      have b : Shape.square.Local p level (-t) (δ p+0.4141*(m-6*δ p)) := by
        apply Local.scaled false (m-6*δ p) (4/5) 0.4141 (orient_flag h.bound false) _ ord
          (by norm_num) (by norm_num) _ _ long_five
        all_goals by_cases e : p.val = 2 <;>
          norm_num [vd,vf,depth,wild,Shape.n,δ,e] at ord ⊢ <;> linarith
      refine ⟨_,_,a,b,?_⟩
      rw [pad_exact vt,pad_exact vt.neg,min_self]
      linarith
  · have j := from_minus h vt pos
    have i : JExact t 0 (0-0) := by simpa using j
    apply (idle (d := -δ p) i (by norm_num) le_rfl (by rw [abs_zero]; linarith)).mono
    rw [min_self]
    have b := hm.discrete (by linarith)
    have two : δ p = 1 := (delta_cases p).resolve_left (by intro h; linarith)
    rcases hm.level with rfl|⟨rfl,_⟩ <;> linarith

theorem side (hm : Tier rate m) (h : JExact (r^2-1) (m-2*δ p) (m-2*δ p-1)) :
    paid p r (rate*m-7.7*δ p) := by
  have up := (two p).two_le
  have low := hm.low
  rcases h.peel_sq_one (two p) (by linarith) (by linarith) with ⟨l,_⟩|⟨l,_⟩
  · exact hit hm l
  · have q := l.neg
    rw [show -(r+1) = -r-1 by ring] at q
    simpa using (hit hm q).flip

end Quarter
