/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Integrality in the coefficient ring and one uniform loss for the finite places. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {s : Spec} {m : Chart} {r : Cover} {X Y Z : ℤ} {p : Nat.Primes} {w t c : PadicAlgCl p.val}

def Spec.fee (s : Spec) (p : Nat.Primes) : ℝ := ν p s.D

theorem Spec.fee_nn (s : Spec) (p : Nat.Primes) : 0 ≤ s.fee p := nonneg p _

theorem Spec.split (s : Spec) (p : Nat.Primes) : s.fee p = 0 ∨ 1 ≤ s.fee p := by
  unfold fee
  rcases val_cases p s.D with a|a|a <;> first | left; linarith | right; linarith

theorem ShapeOK.dval (a : ShapeOK s) (p : Nat.Primes) :
    VExact p.val (s.D:PadicAlgCl p.val) (s.fee p) := by
  have n : (s.D:ℤ) ≠ 0 := by exact_mod_cast a.den.1.ne'
  simpa only [Int.cast_natCast,Spec.fee] using (exact_int p n).val

theorem ShapeOK.two (a : ShapeOK s) (p : Nat.Primes) : δ p ≤ s.fee p := by
  obtain ⟨b,e⟩ := a.den.2
  apply (a.dval p).bound_iff.mp
  rw [e,Nat.cast_mul,Nat.cast_ofNat]
  simpa only [add_zero] using (HigherPowerful.Quartic.two p).bound.mul (Campana.vint p b)

theorem Six.lower {d : ℝ} (u : Six) (hw : VBound p.val w d) (hd : d ≤ 0) :
    VBound p.val (u.ev w) (5*d) := by
  have v (x : ℤ) := (JBound.intCast (p:=p.val) x).val
  unfold ev
  exact ((((((v u.c0).mono (by linarith)).add (((v u.c1).mul hw).mono (by linarith))).add
    (((v u.c2).mul (hw.pow 2)).mono (by norm_num; linarith))).add
    (((v u.c3).mul (hw.pow 3)).mono (by norm_num; linarith))).add
    (((v u.c4).mul (hw.pow 4)).mono (by norm_num; linarith))).add
    (((v u.c5).mul (hw.pow 5)).mono (by norm_num))

theorem Six.integral (u : Six) (hw : VBound p.val w 0) : VBound p.val (u.ev w) 0 :=
  (u.lower hw le_rfl).mono (by norm_num)

theorem Six.Root.integral {g : Six} (hw : g.Root w) : VBound p.val w 0 := by
  by_cases a : w=0
  · rw [a]; exact VBound.zero
  obtain ⟨d,v⟩ := VExact.exists (p:=p.val) a
  apply v.bound_iff.mpr
  by_contra! h
  have t := v.pow 6
  rw [hw,Nat.cast_ofNat] at t
  linarith [t.bound_iff.mp (g.lower v.bound h.le)]

theorem Row.integral (u : Row) (hw : VBound p.val w 0) (ht : VBound p.val t 0) :
    VBound p.val (u.value w t) 0 := by
  induction u with
  | nil => exact VBound.zero
  | cons a x ih => exact (a.integral hw).add (Campana.vprod ht ih)

theorem Row.diff (u : Row) {z : PadicAlgCl p.val} {d : ℝ} (hw : VBound p.val w 0)
    (ht : VBound p.val t 0) (hz : VBound p.val z 0) (h : VBound p.val (t-z) d) :
    VBound p.val (u.value w t-u.value w z) d := by
  induction u with
  | nil => rw [value,value,sub_self]; exact VBound.zero
  | cons a x ih =>
    rw [value,value]
    have b := h.mul (Row.integral x hw hz)
    have c := ht.mul ih
    rw [add_zero] at b
    rw [zero_add] at c
    apply (b.add c).congr
    ring

theorem Spec.divBy.order {a b : Six} (h : s.divBy a b) (hs : ShapeOK s) (hw : s.g.Root w) :
    ∃ d, VExact p.val (a.ev w) d ∧ 0 ≤ d ∧ d ≤ s.fee p := by
  obtain ⟨d,v⟩ := VExact.exists (p:=p.val) (h.ne hs hw)
  refine ⟨d,v,v.bound_iff.mp (a.integral hw.integral),?_⟩
  apply (hs.dval p).bound_iff.mp
  rw [← h.eq hw]
  simpa only [add_zero] using v.bound.mul (b.integral hw.integral)

end Atlas
