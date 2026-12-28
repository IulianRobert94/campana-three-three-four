/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Harmonic.Site
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Approximate differentiation of the harmonic map away from the primes two and three. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Campana (Taylor Orders)
variable {X Y Z : ℤ} {p : Nat.Primes} {w t c : PadicAlgCl p.val}
  {v i j f g h y : ℝ}
variable {J : Jet p.val} {u : ℂ_[p.val]} {k : ℝ}

theorem derivative (hw : w^2 = -2) (z : δ p = 0) (J : Jet p.val) :
    Taylor J w 0 0 0 := by
  have b : JExact (w^2) 0 (0-0) := by
    rw [hw,sub_zero]
    have w0 : JBound (2 : PadicAlgCl p.val) 0 0 := by
      simpa only [Nat.cast_ofNat] using JBound.natCast (p:=p.val) 2
    exact ⟨by simpa only [z] using (two p).neg,w0.neg.der⟩
  have d : VExact p.val ((2:ℕ) : PadicAlgCl p.val) 0 := by
    simpa only [Nat.cast_ofNat,z] using two p
  refine ⟨le_rfl,root_int hw,?_⟩
  rw [sub_zero]
  have y0 := (b.of_pow d).der J
  rw [Nat.cast_ofNat] at y0
  exact y0.mono (by norm_num)

theorem factors (hw : w^2 = -2) (z : δ p=0) (x : Taylor J t u 0 0) :
    Taylor J (F w t) ((dF w t:PadicAlgCl p.val)*u) 0 0 ∧
    Taylor J (G w t) ((dG w t:PadicAlgCl p.val)*u) 0 0 ∧
    Taylor J (H w t) ((dH w t:PadicAlgCl p.val)*u) 0 0 := by
  have r := derivative hw z J
  have v16 : Taylor J (16 : PadicAlgCl p.val) 0 0 0 := by
    simpa only [Nat.cast_ofNat] using Taylor.const_num J le_rfl 16
  have v3 : Taylor J (3 : PadicAlgCl p.val) 0 0 0 := by
    simpa only [Nat.cast_ofNat] using Taylor.const_num J le_rfl 3
  have v24 : Taylor J (24 : PadicAlgCl p.val) 0 0 0 := by
    simpa only [Nat.cast_ofNat] using Taylor.const_num J le_rfl 24
  have v4 : Taylor J (4 : PadicAlgCl p.val) 0 0 0 := by
    simpa only [Nat.cast_ofNat] using Taylor.const_num J le_rfl 4
  have v12 : Taylor J (12 : PadicAlgCl p.val) 0 0 0 := by
    simpa only [Nat.cast_ofNat] using Taylor.const_num J le_rfl 12
  have v8 : Taylor J (8 : PadicAlgCl p.val) 0 0 0 := by
    simpa only [Nat.cast_ofNat] using Taylor.const_num J le_rfl 8
  have v7 : Taylor J (7 : PadicAlgCl p.val) 0 0 0 := by
    simpa only [Nat.cast_ofNat] using Taylor.const_num J le_rfl 7
  have x2 := x.pow 2
  have x3 := x.pow 3
  rw [mul_zero] at x2 x3
  have a := (v3.mul r).mul x2
  have b := (v12.mul r).mul x2
  have d := (v7.mul r).mul x
  have u0 := v16.mul x3
  have u1 := v24.mul x
  have u2 := v4.mul r
  have u3 := v4.mul x3
  have u4 := v3.mul x
  have u5 := v8.mul r
  have u6 := v4.mul x2
  simp only [zero_add] at a b d u0 u1 u2 u3 u4 u5 u6
  refine ⟨?_,?_,?_⟩
  · convert ((u0.add a).sub u1).add u2 using 1
    all_goals first | rfl | simp only [dF,PadicComplex.coe_eq,map_sub,map_add,map_mul,
      map_ofNat,map_pow,Nat.cast_ofNat]
    all_goals ring
  · convert ((u3.add b).add u4).sub u5 using 1
    all_goals first | rfl | simp only [dG,PadicComplex.coe_eq,map_add,map_mul,
      map_ofNat,map_pow,Nat.cast_ofNat]
    all_goals ring
  · convert (u6.sub d).add v4 using 1
    all_goals first | rfl | simp only [dH,PadicComplex.coe_eq,map_sub,map_mul,
      map_ofNat,map_pow,Nat.cast_ofNat]
    all_goals ring

structure Sample (J : Jet p.val) (w t : PadicAlgCl p.val) (u : ℂ_[p.val])
    (v i j f g h k : ℝ) : Prop where
  dx : Taylor J t u v k
  di : Taylor J (t-1) u i k
  dj : Taylor J (t+1) u j k
  df : Taylor J (F w t) ((dF w t:PadicAlgCl p.val)*u) f k
  dg : Taylor J (G w t) ((dG w t:PadicAlgCl p.val)*u) g k
  dh : Taylor J (H w t) ((dH w t:PadicAlgCl p.val)*u) h k
  dw : Taylor J w 0 0 k

namespace Sample
variable (a : Sample J w t u v i j f g h k)
include a

theorem first : Taylor J (A w t) ((dA w t:PadicAlgCl p.val)*u) (3*f) k := by
  have b : Taylor J (2:PadicAlgCl p.val) 0 0 k := by
    simpa only [Nat.cast_ofNat] using Taylor.const_num J a.dx.nn 2
  convert b.mul (a.df.pow 3) using 1
  all_goals first | rfl | simp only [dA,PadicComplex.coe_eq,map_mul,map_ofNat,map_pow,Nat.cast_ofNat]
  all_goals ring

theorem second : Taylor J (B w t) ((dB w t:PadicAlgCl p.val)*u) (v+3*g) k := by
  have b : Taylor J (4:PadicAlgCl p.val) 0 0 k := by
    simpa only [Nat.cast_ofNat] using Taylor.const_num J a.dx.nn 4
  convert ((b.mul a.dw).mul a.dx).mul (a.dg.pow 3) using 1
  all_goals first | rfl | simp only [dB,PadicComplex.coe_eq,map_mul,map_add,map_ofNat,map_pow,
    Nat.cast_ofNat]
  all_goals ring

theorem last : Taylor J (C w t) ((dC w t:PadicAlgCl p.val)*u) (i+j+4*h) k := by
  convert ((a.dw.mul a.di).mul a.dj).mul (a.dh.pow 4) using 1
  all_goals first | rfl | simp only [dC,PadicComplex.coe_eq,map_mul,map_add,map_sub,map_one,
    map_ofNat,map_pow,Nat.cast_ofNat]
  all_goals ring
end Sample

end Harmonic
