/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Harmonic.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Common content and the six valuations in the integral chart. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Campana (vint vprod vsq)
variable {X Y Z : ℤ} {p : Nat.Primes} {w t c : PadicAlgCl p.val}
  {v i j f g h y : ℝ}

theorem root_val (hw : w^2= -2) : VExact p.val w (δ p/2) := by
  have hn : w ≠ 0 := by intro u; rw [u] at hw; norm_num at hw
  obtain ⟨a,ha⟩ := VExact.exists (p:=p.val) hn
  have q := ha.pow 2
  rw [hw,Nat.cast_ofNat] at q
  rwa [show δ p / 2 = a by linarith [q.unique (two p).neg]]

theorem root_int (hw : w^2= -2) : VBound p.val w 0 :=
  (root_val hw).bound.mono (by linarith [(marks p).1])

theorem four (p : Nat.Primes) : VExact p.val (4:PadicAlgCl p.val) (2*δ p) := by
  convert (two p).pow 2 using 1; norm_num

theorem denom_val (p : Nat.Primes) :
    VExact p.val (denom:PadicAlgCl p.val) (11*δ p+21*γ p) := by
  simpa only [denom,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
    ((two p).pow 11).mul ((three p).pow 21)

structure Site (p : Nat.Primes) (X Y Z : ℤ) (w t c : PadicAlgCl p.val)
    (v i j f g h y : ℝ) : Prop extends Point X Y Z w t c where
  rel : Data X Y Z
  integral : VBound p.val t 0
  vt : VExact p.val t v
  vi : VExact p.val (t-1) i
  vj : VExact p.val (t+1) j
  vf : VExact p.val (F w t) f
  vg : VExact p.val (G w t) g
  vh : VExact p.val (H w t) h
  vy : VExact p.val c y

theorem Point.values (d : Data X Y Z) (u : Point X Y Z w t c) (ht : VBound p.val t 0) :
    ∃ v i j f g h y : ℝ, Site p X Y Z w t c v i j f g h y := by
  obtain ⟨a,b,c0,d0,e,k⟩ := u.factors d
  exact ⟨_,_,_,_,_,_,_,u,d,ht,vExact_padVal a,vExact_padVal b,vExact_padVal c0,
    vExact_padVal d0,vExact_padVal e,vExact_padVal k,vExact_padVal u.ne⟩

namespace Site
variable (s : Site p X Y Z w t c v i j f g h y)
include s

theorem first_order : δ p + 3*f = y+ν p X := by
  have r := (two p).mul (s.vf.pow 3)
  rw [Nat.cast_ofNat,← A,s.first] at r
  exact r.unique (s.vy.mul (exact_int p s.rel.hx).val)

theorem second_order : 2*δ p + δ p/2 + v + 3*g = y+ν p Y := by
  have r := (((four p).mul (root_val s.root)).mul s.vt).mul (s.vg.pow 3)
  rw [Nat.cast_ofNat,← B,s.second s.rel] at r
  exact r.unique (s.vy.mul (exact_int p s.rel.hy).val)

theorem last_order : δ p/2+i+j+4*h = y+ν p Z := by
  have r := (((root_val s.root).mul s.vi).mul s.vj).mul (s.vh.pow 4)
  rw [Nat.cast_ofNat,← C,s.last] at r
  exact r.unique (s.vy.mul (exact_int p s.rel.hz).val)

theorem units : 0 ≤ v ∧ 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ f ∧ 0 ≤ g ∧ 0 ≤ h := by
  have a := s.integral
  have q := vsq a
  have k : VBound p.val (t^3) 0 := by simpa only [mul_zero] using a.pow 3
  have z := root_int s.root
  have o : VBound p.val (1:PadicAlgCl p.val) 0 := VExact.one.bound
  have v16 : VBound p.val (16 : PadicAlgCl p.val) 0 := by
    simpa only [Nat.cast_ofNat] using vint p 16
  have v3 : VBound p.val (3 : PadicAlgCl p.val) 0 := by
    simpa only [Nat.cast_ofNat] using vint p 3
  have v24 : VBound p.val (24 : PadicAlgCl p.val) 0 := by
    simpa only [Nat.cast_ofNat] using vint p 24
  have v4 : VBound p.val (4 : PadicAlgCl p.val) 0 := by
    simpa only [Nat.cast_ofNat] using vint p 4
  have v12 : VBound p.val (12 : PadicAlgCl p.val) 0 := by
    simpa only [Nat.cast_ofNat] using vint p 12
  have v8 : VBound p.val (8 : PadicAlgCl p.val) 0 := by
    simpa only [Nat.cast_ofNat] using vint p 8
  have v7 : VBound p.val (7 : PadicAlgCl p.val) 0 := by
    simpa only [Nat.cast_ofNat] using vint p 7
  refine ⟨s.vt.bound_iff.mp a,s.vi.bound_iff.mp (a.sub o),s.vj.bound_iff.mp (a.add o),
    s.vf.bound_iff.mp ?_,s.vg.bound_iff.mp ?_,s.vh.bound_iff.mp ?_⟩
  · exact (((vprod v16 k).add (vprod (vprod v3 z) q)).sub (vprod v24 a)).add (vprod v4 z)
  · exact (((vprod v4 k).add (vprod (vprod v12 z) q)).add (vprod v3 a)).sub (vprod v8 z)
  · exact ((vprod v4 q).sub (vprod (vprod v7 z) a)).add v4

theorem common : 0 ≤ y ∧ y ≤ 11*δ p+21*γ p := by
  constructor
  · have d := (marks p).1
    rcases s.rel.primitive p with ha|ha <;> linarith [s.first_order,s.last_order,s.units]
  · have u := s.integral
    have a := root_int s.root
    have z := bezout s.root t
    rw [s.first,s.last] at z
    apply (denom_val p).bound_iff.mp
    rw [← z]
    have x := (row_integral left a u).mul (s.vy.bound.mul (JBound.intCast X).val)
    have b := (row_integral right a u).mul (s.vy.bound.mul (JBound.intCast Z).val)
    simpa only [zero_add,add_zero] using x.add b

end Site

end Harmonic
