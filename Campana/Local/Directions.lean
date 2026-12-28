/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Local.Mode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! A short or long flag at a marked point. Flat prices remain usable with an arbitrary derivative loss. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LocalJet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

namespace Mode
variable {p : Nat.Primes} {x : PadicAlgCl p.val} {i B : ℝ} (a : Mode)

theorem standard (short : Bool) (hz : δ p + γ p = 0)
    (hi : (a.depthMin:ℝ) ≤ i) (h : JBound (x-ε short) i (i-1)) :
    a.geo.Local p a.q x (i*a.value short) := by
  obtain ⟨d,w,y,f,j⟩ := a.geometry p short
  have min0 : 1 ≤ (a.depthMin:ℝ) := by cases a <;> norm_num [depthMin]
  have v0 : a.geo.vd p.val=0 := by linarith
  have v1 : a.geo.wild p.val=0 := by linarith
  have v2 : a.geo.vf p.val short=0 := by linarith
  have dd : 1 ≤ i/(a.depthMin:ℝ) := (one_le_div (by linarith)).mpr hi
  apply Local.scaled short i a.factor (a.value short) h _ _ _ _ _ _ (a.deep short)
  · rw [v2]; linarith
  · linarith
  · linarith
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) min0 |>.trans (by norm_num))
  · unfold factor; exact sub_le_self _ (by positivity)
  · rw [depth,v1,v0,v2]; linarith
  · rw [depth,v1,v0,v2,factor,mul_sub,mul_one,← mul_div_assoc,mul_one]
    linarith

private theorem offset (short : Bool) : JExact (p:=p.val) (ε short) 0 0 := by
  cases short
  · exact ⟨VExact.one.neg,JExact.one.bound.neg.der⟩
  exact JExact.one

theorem near (short : Bool) (h : JExact (x-ε short) i (i-B)) (hi : 0 < i)
    (base : 1 ≤ B) :
    a.geo.Local p a.q x (i*a.value short-B-2.4*(δ p+γ p)) := by
  obtain ⟨d,w,y,f,j⟩ := a.geometry p short
  have hb : 0 ≤ B := by linarith
  have up : a.value short ≤ 0.7 := by
    unfold value; split <;> linarith [a.coeff]
  have n0 : 0 ≤ δ p + γ p := by linarith
  by_cases e : B+2*(δ p+γ p) < i
  · let z := i-B-2*(δ p+γ p)
    have v : JBound (x-ε short) (i-B+1) (i-B+1-1) := by
      exact h.bound.mono (by linarith) (by linarith)
    apply Local.scaled short z 1 (a.value short) v _ _ (by norm_num) le_rfl _ _ (a.flat short)
    · unfold z
      linarith only [f,hb,n0,mul_le_mul_of_nonneg_left up hb,mul_le_mul_of_nonneg_left up n0]
    · linarith
    · unfold z; linarith
    · unfold z depth; linarith
    · unfold z depth; linarith
  have r := offset (p:=p) short
  have u := r.val.add_of_lt h.val.bound hi
  rw [add_sub_cancel] at u
  have v := r.bound.add_min h.bound
  rw [add_sub_cancel] at v
  have b : JExact x 0 (0-max 0 (B-i)) :=
    (v.exact u).mono (by rw [min_def,max_def]; split_ifs <;> linarith)
  apply Local.inactive b (le_max_left ..)
  rw [abs_zero,zero_div,add_zero]
  have l := mul_le_mul_of_nonneg_left up hi.le
  rw [max_def]
  split <;> exact le_min (by linarith) (by linarith)

end Mode

end LocalJet
