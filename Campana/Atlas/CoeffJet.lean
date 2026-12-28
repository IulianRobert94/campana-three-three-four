/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Site
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Implicit differentiation of the coefficient generator, with uniform loss for the entire ring. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Campana (Taylor)
variable {s : Spec} {m : Chart} {r : Cover} {X Y Z : ℤ} {p : Nat.Primes} {w t c : PadicAlgCl p.val}
variable {J : Jet p.val} {u : ℂ_[p.val]} {k : ℝ}

theorem int_jet (J : Jet p.val) (hk : 0 ≤ k) (n : ℤ) :
    Taylor J (n:PadicAlgCl p.val) 0 0 k := by
  refine ⟨hk,(JBound.intCast n).val,?_⟩
  rw [sub_zero]
  exact ((JBound.intCast n).der J).mono (by linarith)

theorem Six.jet (x : Six) (hw : Taylor J w u 0 k) :
    Taylor J (x.ev w) ((x.deriv.ev w:PadicAlgCl p.val)*u) 0 k := by
  have v (n : ℤ) := int_jet J hw.nn n
  have a := (v x.c1).mul hw
  have b := (v x.c2).mul (hw.pow 2)
  have c := (v x.c3).mul (hw.pow 3)
  have d := (v x.c4).mul (hw.pow 4)
  have e := (v x.c5).mul (hw.pow 5)
  simp only [zero_add,mul_zero] at a b c d e
  have h := (((((v x.c0).add a).add b).add c).add d).add e
  unfold ev deriv
  convert h using 1
  norm_num [PadicComplex.coe_eq,map_ofNat]
  ring

theorem Valid.jet_root (a : Valid s m) (b : ShapeOK s) (hw : s.g.Root w) (J : Jet p.val) :
    Taylor J w 0 0 (s.fee p) := by
  have w0 := Taylor.self J le_rfl hw.integral
  have s6 := w0.pow 6
  rw [mul_zero] at s6
  have v := (s6.sub (s.g.jet w0)).vanishes (sub_eq_zero.mpr hw)
  obtain ⟨t,vt,_,h⟩ := a.jac.order b hw
  refine ⟨s.fee_nn p,hw.integral,?_⟩
  rw [sub_zero]
  apply vt.coe.cancel_left
  rw [Six.ev_jac]
  norm_num [PadicComplex.coe_eq,map_ofNat] at v ⊢
  apply (v.mono (by linarith)).congr
  ring

theorem Valid.jet_coeff (a : Valid s m) (b : ShapeOK s) (hw : s.g.Root w)
    (J : Jet p.val) (x : Six) : Taylor J (x.ev w) 0 0 (s.fee p) := by
  simpa only [mul_zero] using x.jet (a.jet_root b hw J)

theorem Row.jet (x : Row) (hw : Taylor J w 0 0 k) (ht : Taylor J t u 0 k) :
    Taylor J (x.value w t) ((x.rd.value w t : PadicAlgCl p.val)*u) 0 k := by
  induction x with
  | nil =>
    rw [value,rd,value,PadicComplex.coe_eq,map_zero,zero_mul]
    simpa only [Int.cast_zero] using int_jet J ht.nn 0
  | cons a x ih =>
    have b := ht.mul ih
    rw [add_zero] at b
    have d := a.jet hw
    rw [mul_zero] at d
    rw [value,rd,value_plus,value,Six.ev_ofInt,Int.cast_zero,zero_add]
    convert d.add b using 1
    simp only [PadicComplex.coe_eq,map_add,map_mul]
    ring

end Atlas
