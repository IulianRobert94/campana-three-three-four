/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Harmonic.Differential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The Wronskian cancels every high order except one copy of each of the six factors. -/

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

structure Clean (p : Nat.Primes) (X Y Z : ℤ) (w t c : PadicAlgCl p.val)
    (v i j f g h y : ℝ) : Prop extends Site p X Y Z w t c v i j f g h y where
  ord : Orders p X Y Z
  two0 : δ p = 0
  three0 : γ p = 0

def depthSum (v i j f g h : ℝ) := v+i+j+f+g+h

namespace Clean
variable (s : Clean p X Y Z w t c v i j f g h y)
include s

theorem content : y=0 := by linarith [s.common,s.two0,s.three0]

theorem cx : 3*f = ν p X := by linarith [s.content,s.two0,s.first_order]
theorem cy : v+3*g = ν p Y := by linarith [s.content,s.two0,s.second_order]
theorem cz : i+j+4*h = ν p Z := by linarith [s.content,s.two0,s.last_order]

theorem wr_order : VExact p.val (wr w t) (2*f+2*g+3*h) := by
  have b : VExact p.val (-8:PadicAlgCl p.val) 0 := by
    convert ((two p).pow 3).neg using 1 <;> norm_num [s.two0]
  have u := ((((b.mul (root_val s.root)).mul (s.vf.pow 2)).mul (s.vg.pow 2)).mul (s.vh.pow 3))
  simpa only [wr,s.two0,zero_div,zero_add,Nat.cast_ofNat] using u

private theorem jetX (a : Sample J w t u v i j f g h k)
    (lo : ν p X = 0 ∨ 1 ≤ k) (lz : ν p Z = 0 ∨ 1 ≤ k) :
    VBound p.val ((wr w t:PadicAlgCl p.val)*u) (ν p Z+ν p X-k) := by
  have b := a.first
  have r := a.last
  rw [s.cx] at b
  rw [s.cz] at r
  have d := (Taylor.cast_int J s.rel.hx a.dx.nn lo).mul r
  have z := (Taylor.cast_int J s.rel.hz a.dx.nn lz).mul b
  rw [add_comm (ν p X)] at d
  have cancel : (Z:PadicAlgCl p.val)*A w t - (X:PadicAlgCl p.val)*C w t = 0 := by
    rw [s.first,s.last]; ring
  have r0 := (z.sub d).vanishes cancel
  have q0 := (s.vy.coe.bound.mul r0)
  rw [s.content,zero_add] at q0
  apply q0.congr
  rw [← wrA s.root,s.first,s.last]
  simp only [PadicComplex.coe_eq,map_sub,map_mul]
  ring

private theorem jetY (a : Sample J w t u v i j f g h k)
    (lo : ν p Y = 0 ∨ 1 ≤ k) (lz : ν p Z = 0 ∨ 1 ≤ k) :
    VBound p.val ((wr w t:PadicAlgCl p.val)*u) (ν p Z+ν p Y-k) := by
  have b := a.second
  have r := a.last
  rw [s.cy] at b
  rw [s.cz] at r
  have d := (Taylor.cast_int J s.rel.hy a.dx.nn lo).mul r
  have z := (Taylor.cast_int J s.rel.hz a.dx.nn lz).mul b
  rw [add_comm (ν p Y)] at d
  have cancel : (Z:PadicAlgCl p.val)*B w t - (Y:PadicAlgCl p.val)*C w t = 0 := by
    rw [s.second s.rel,s.last]; ring
  have r0 := (z.sub d).vanishes cancel
  have q0 := (s.vy.coe.bound.neg.mul r0)
  rw [s.content,zero_add] at q0
  apply q0.congr
  rw [← neg_neg (wr w t),← wrB s.root,s.second s.rel,s.last]
  simp only [PadicComplex.coe_eq,map_sub,map_mul,map_neg]
  ring

theorem implicit (a : Sample J w t u v i j f g h k)
    (lx : ν p X = 0 ∨ 1 ≤ k) (ly : ν p Y = 0 ∨ 1 ≤ k) (lz : ν p Z = 0 ∨ 1 ≤ k) :
    VBound p.val u (depthSum v i j f g h-k) := by
  apply s.wr_order.coe.cancel_left
  unfold depthSum
  rcases Campana.prim_xy s.rel p with x|z
  · exact (s.jetY a ly lz).mono (by linarith only [x,s.cx,s.cy,s.cz])
  · exact (s.jetX a lx lz).mono (by linarith only [z,s.cx,s.cy,s.cz])

theorem assemble (base : Taylor J t u 0 0)
    (hr : Taylor J t u v k) (hi : Taylor J (t-1) u i k) (hj : Taylor J (t+1) u j k)
    (bound : f+g+h ≤ k) : Sample J w t u v i j f g h k := by
  obtain ⟨hl,hm,he⟩ := Harmonic.factors s.root s.two0 base
  obtain ⟨_,_,_,a,b,d⟩ := s.units
  have dw := derivative s.root s.two0 J
  exact ⟨hr,hi,hj,hl.promote s.vf (by linarith) a,hm.promote s.vg (by linarith) b,
    he.promote s.vh (by linarith) d,hr.nn,dw.val,dw.err.mono (by linarith [hr.nn])⟩

end Clean

end Harmonic
