/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The Wronskian cancels every high order except one copy of each moving factor. -/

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

def total (v i j f g h q : ℝ) := v+i+j+f+g+h+q

namespace Site
variable (u : Site s m p X Y Z w t c v i j f g h q a b d e y)
include u

private theorem jetX (z0 : Sample m J w t U X Y Z y k)
    (lo : ν p X = 0 ∨ 1 ≤ k) (lz : ν p Z = 0 ∨ 1 ≤ k) :
    VBound p.val ((m.det w t:PadicAlgCl p.val)*U) (y+(ν p Z+(y+ν p X)-k)) := by
  have v0 := Taylor.mul (Taylor.cast_int J u.rel.hx z0.nn lo) z0.last
  have v1 := Taylor.mul (Taylor.cast_int J u.rel.hz z0.nn lz) z0.first
  rw [show ν p X+(y+ν p Z)=ν p Z+(y+ν p X) by ring] at v0
  have cancel : (Z:PadicAlgCl p.val)*m.A.value w (t^2) +
      (X:PadicAlgCl p.val)*m.C.value w (t^2) = 0 := by
    rw [u.first,u.last]; ring
  have z := (v1.add v0).vanishes cancel
  apply (u.vy.coe.bound.neg.mul z).congr
  rw [Chart.det,Chart.det.wrAux,u.first,u.last]
  simp only [PadicComplex.coe_eq,map_sub,map_mul,map_neg,map_ofNat]
  ring

private theorem jetY (z0 : Sample m J w t U X Y Z y k)
    (lo : ν p Y = 0 ∨ 1 ≤ k) (lz : ν p Z = 0 ∨ 1 ≤ k) :
    VBound p.val ((m.det w t:PadicAlgCl p.val)*U) (y+(ν p Z+(y+ν p Y)-k)) := by
  have v0 := Taylor.mul (Taylor.cast_int J u.rel.hy z0.nn lo) z0.last
  have v1 := Taylor.mul (Taylor.cast_int J u.rel.hz z0.nn lz) z0.second
  rw [show ν p Y+(y+ν p Z)=ν p Z+(y+ν p Y) by ring] at v0
  have cancel : (Z:PadicAlgCl p.val)*m.B.value w (t^2) -
      (Y:PadicAlgCl p.val)*m.C.value w (t^2) = 0 := by
    rw [u.second u.rel,u.last]; ring
  have z := (v1.sub v0).vanishes cancel
  apply (u.vy.coe.bound.neg.mul z).congr
  rw [u.ok.detB,u.second u.rel,u.last]
  simp only [PadicComplex.coe_eq,map_sub,map_mul,map_neg,map_ofNat]
  ring

theorem implicit (z0 : Sample m J w t U X Y Z y k)
    (lx : ν p X = 0 ∨ 1 ≤ k) (ly : ν p Y = 0 ∨ 1 ≤ k) (lz : ν p Z = 0 ∨ 1 ≤ k) :
    VBound p.val U (total v i j f g h q - 2*s.fee p - k) := by
  apply u.det_order.coe.cancel_left
  unfold total
  have ho : (m.i:ℝ)+m.o=1 := by exact_mod_cast u.ok.branch.1
  have h0 := congrArg (· *(2*v)) ho
  obtain ⟨ca,_,cb,_,cc,_,_,ce⟩ := u.co
  have cnt := u.common.2
  rcases Campana.prim_xy u.rel p with x|z
  · exact (u.jetY z0 ly lz).mono (by
      linarith only [x,h0,ca,cb,cc,ce,cnt,u.first_order,u.second_order,u.last_order])
  · exact (u.jetX z0 lx lz).mono (by
      linarith only [z,h0,ca,cb,cc,ce,cnt,u.first_order,u.second_order,u.last_order])

end Site

end Atlas
