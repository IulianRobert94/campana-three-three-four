/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Jet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! A common relative error for the three coordinates, independent of the multiplicities. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Campana (Taylor)
variable {s : Spec} {m : Chart} {r : Cover} {X Y Z : ℤ} {p : Nat.Primes} {w t c : PadicAlgCl p.val}
  {v i j f g h q a b d e y : ℝ}
variable {J : Jet p.val} {U : ℂ_[p.val]} {k : ℝ}

structure Sample (m : Chart) (J : Jet p.val) (w t : PadicAlgCl p.val) (U : ℂ_[p.val])
    (X Y Z : ℤ) (y k : ℝ) : Prop where
  nn : 0 ≤ k
  first : TJ J w t U m.A (y+ν p X) k
  second : TJ J w t U m.B (y+ν p Y) k
  last : TJ J w t U m.C (y+ν p Z) k

namespace Site
variable (u : Site s m p X Y Z w t c v i j f g h q a b d e y)
include u

theorem assemble (base : Taylor J t U 0 (s.fee p))
    (hr : Taylor J t U v k) (hi : Taylor J (t-1) U i k) (hj : Taylor J (t+1) U j k)
    (bound : f+g+h+q+2*s.fee p ≤ k) :
    Sample m J w t U X Y Z y k := by
  obtain ⟨_,_,_,hf,hg,hh,hq⟩ := u.units
  obtain ⟨ca,da,cb,db,cc,dc,_⟩ := u.co
  have wr := u.ok.jet_root u.shape u.root J
  have sa := (u.ok.jet_coeff u.shape u.root J m.a).promote u.va (k:=k) (by linarith) ca
  have sb := (u.ok.jet_coeff u.shape u.root J m.b).promote u.vb (k:=k) (by linarith) cb
  have sc := (u.ok.jet_coeff u.shape u.root J m.c).promote u.vd (k:=k) (by linarith) cc
  have sf := (TJ.raw m.F wr base).promote u.vf (k:=k) (by linarith [base.nn]) hf
  have sg := (TJ.raw m.G wr base).promote u.vg (k:=k) (by linarith [base.nn]) hg
  have sh := (TJ.raw m.H wr base).promote u.vh (k:=k) (by linarith [base.nn]) hh
  have sq := (TJ.raw m.Q wr base).promote u.vq (k:=k) (by linarith [base.nn]) hq
  have z := TJ.variableRow (w:=w) hr
  refine ⟨hr.nn,?_,?_,?_⟩
  · rw [← u.first_order]
    refine TJ.replace u.ok.ma ?_
    exact TJ.mul u.root (TJ.mul u.root (TJ.scalar sa) (TJ.minusOne hi hj))
      (TJ.mul u.root (z.pow u.root m.i) (sf.pow u.root s.k))
  · rw [← u.second_order]
    refine TJ.replace u.ok.mb ?_
    simpa only [Nat.cast_ofNat,Chart.facB] using TJ.mul u.root (TJ.scalar sb) (sq.pow u.root 2)
  · rw [← u.last_order]
    refine TJ.replace u.ok.mc ?_
    exact TJ.mul u.root (TJ.mul u.root (TJ.scalar sc) (z.pow u.root m.o))
      (TJ.mul u.root (sg.pow u.root s.l) (sh.pow u.root s.j))

end Site

end Atlas
