/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Harmonic.Depth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! A change of variable moves either opposite pair of marked points to the two contact flags. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open LocalJet.Mode (cubic)
open Campana (Primitive)

def flip {K : Type*} [Field K] (t : K) := (t-1)/(t+1)

theorem flip_inv {K : Type*} [Field K] {t : K} (h : t≠0) : flip t⁻¹ = -flip t := by
  rw [flip,flip,show t⁻¹-1=(1-t)/t by field_simp,show t⁻¹+1=(t+1)/t by field_simp; ring,
    div_div_div_cancel_right₀ h,← neg_div,neg_sub]

theorem flip_sub {K : Type*} [Field K] {t : K} (h : t+1≠0) : flip t-1 = -2/(t+1) := by
  unfold flip
  field_simp
  ring

theorem flip_add {K : Type*} [Field K] {t : K} (h : t+1≠0) : flip t+1 = 2*t/(t+1) := by
  unfold flip
  field_simp
  ring

variable {X Y Z : ℤ} {p : Nat.Primes} {w t c : PadicAlgCl p.val}
  {v i j f g h y : ℝ}

def Paid (x : PadicAlgCl p.val) := hex.Local p 4 x (cubic.reward x)

private theorem active_left {x : PadicAlgCl p.val} (z : δ p + γ p = 0)
    (r : JExact (x-1) i (i-1)) (l : 3 ≤ i) (e : VExact p.val (x+1) 0) : Paid x := by
  rw [Paid,LocalJet.Mode.reward,r.val.padVal,e.padVal,max_eq_right (by linarith : 0 ≤ i),
    max_self,mul_zero,add_zero,mul_comm]
  exact cubic.standard true z (by simpa only [LocalJet.Mode.depthMin,Nat.cast_ofNat] using l) r.bound

private theorem active_right {x : PadicAlgCl p.val} (z : δ p + γ p = 0)
    (r : JExact (x+1) i (i-1)) (l : 3 ≤ i) (e : VExact p.val (x-1) 0) : Paid x := by
  rw [Paid,LocalJet.Mode.reward,r.val.padVal,e.padVal,max_eq_right (by linarith : 0 ≤ i),
    max_self,mul_zero,zero_add,mul_comm]
  exact cubic.standard false z (i:=i) (by simpa only [LocalJet.Mode.depthMin,Nat.cast_ofNat] using l)
    (by rw [ε,ite_eq_right (by decide : ¬ false=true),sub_neg_eq_add]; exact r.bound)

private theorem idle {x : PadicAlgCl p.val} {B : ℝ} (z : γ p=0)
    (r : JExact x v (v-B)) (a : 0 ≤ B) (k : 3*B ≤ |v|)
    (l : padVal (x-1) ≤ 0) (m : padVal (x+1) ≤ 0) : Paid x := by
  rw [Paid,LocalJet.Mode.reward,max_eq_left l,max_eq_left m,mul_zero,mul_zero,add_zero]
  have z0 : hex.wild p.val = 0 := z
  apply Local.inactive r a
  norm_num [vd,z0,Shape.n]
  linarith

namespace Clean
variable (s : Clean p X Y Z w t c v i j f g h y)
include s

theorem direct : Paid t := by
  obtain ⟨av,ai,aj,_⟩ := s.units
  have two := s.two0
  have three := s.three0
  by_cases a : 0 < i
  · have z : j=0 := by rcases s.separated with h|h|h <;> linarith
    exact active_left (by linarith) s.at_i (by linarith [s.signed_depth (by linarith)]) (z ▸ s.vj)
  by_cases b : 0 < j
  · exact active_right (by linarith) s.at_j (by linarith [s.signed_depth (by linarith)])
      (by rw [show (0:ℝ)=i by linarith]; exact s.vi)
  have l := s.vi.padVal.trans_le (le_of_not_gt a)
  have m := s.vj.padVal.trans_le (le_of_not_gt b)
  by_cases z : 0 < v
  · exact idle three s.at_zero (by norm_num) (by linarith [s.zero_depth z,le_abs_self v]) l m
  have q : JExact t v (v-0) := s.base.mono (by linarith)
  exact idle three q le_rfl (by linarith [abs_nonneg v]) l m

theorem opposite (hv : 0 < v) : Paid t⁻¹ := by
  have e := s.vt.inv
  have o : VBound p.val (1:PadicAlgCl p.val) 0 := VExact.one.bound
  have z : -v < 0 := by linarith
  exact idle s.three0 s.at_zero.inv_loss (by norm_num)
    (by linarith [s.zero_depth hv,neg_le_abs (-v)])
    ((e.sub_of_lt o z).padVal.trans_le z.le) ((e.add_of_lt o z).padVal.trans_le z.le)

private theorem flip_small {B : ℝ} (e : v=0) (r : JExact (flip t) (i-j) (i-j-B))
    (a : 0 ≤ B) (k : 3*B ≤ |i-j|) : Paid (flip t) ∧ Paid (-flip t) := by
  have two0 := s.two0
  have l := s.vj.ne
  have u := (two p).neg.div s.vj
  have d := ((two p).mul s.vt).div s.vj
  rw [← flip_sub l] at u
  rw [← flip_add l] at d
  have un := s.units.2.2.1
  constructor
  · exact idle s.three0 r a k (by rw [u.padVal]; linarith) (by rw [d.padVal]; linarith)
  · apply idle s.three0 r.neg a k
    · rw [show -flip t-1 = -(flip t+1) by ring,d.neg.padVal]; linarith
    · rw [show -flip t+1 = -(flip t-1) by ring,u.neg.padVal]; linarith

theorem alternate : Paid (flip t) ∧ Paid (-flip t) := by
  obtain ⟨av,ai,aj,_⟩ := s.units
  have z := s.two0
  have z3 := s.three0
  have l := s.vj.ne
  by_cases a : 0 < v
  · have j0 : j=0 := by rcases s.separated with u|u|u <;> linarith
    have d : JExact (2:PadicAlgCl p.val) 0 (0-1) := by
      have h0 : JBound (2:PadicAlgCl p.val) 0 0 := by
        simpa only [Nat.cast_ofNat] using JBound.natCast (p:=p.val) 2
      exact (h0.exact (z ▸ two p)).mono (by norm_num)
    have b := (d.mul_loss s.at_zero).div_loss s.at_j
    rw [← flip_add l,zero_add,j0,sub_zero] at b
    have u := (two p).neg.div s.vj
    rw [← flip_sub l,z,j0,sub_zero] at u
    constructor
    · exact active_right (by linarith) b (s.zero_depth a) u
    · apply active_left (i:=v) (by linarith) _ (s.zero_depth a)
      · rw [show -flip t+1 = -(flip t-1) by ring]; exact u.neg
      · rw [show -flip t-1 = -(flip t+1) by ring]; exact b.neg
  have e : v=0 := by linarith
  by_cases b : 0 < i+j
  · apply s.flip_small e (s.at_i.div_loss s.at_j) (by norm_num)
    have z4 := s.signed_depth b
    rcases s.separated with u|u|u <;> linarith [le_abs_self (i-j),neg_le_abs (i-j)]
  have l0 : JExact (t-1) i (i-0) := s.unit_i.mono (by linarith)
  have r0 : JExact (t+1) j (j-0) := s.unit_j.mono (by linarith)
  exact s.flip_small e (l0.div_loss r0) le_rfl (by linarith [abs_nonneg (i-j)])

end Clean

end Harmonic
