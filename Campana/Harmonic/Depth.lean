/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Harmonic.Jets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! At a simple marked point, positive depth comes from the full exponent of the associated integer. -/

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

namespace Clean
variable (s : Clean p X Y Z w t c v i j f g h y)
include s

theorem separated : (v=0 ∧ i=0) ∨ (v=0 ∧ j=0) ∨ (i=0 ∧ j=0) := by
  obtain ⟨a,b,c0,_⟩ := s.units
  by_cases z : 0 < v
  · have o : VExact p.val (1:PadicAlgCl p.val) 0 := VExact.one
    right; right
    have d := s.vt.bound
    have left := o.neg.add_of_lt d z
    have right := o.add_of_lt d z
    rw [add_comm,← sub_eq_add_neg] at left
    rw [add_comm] at right
    exact ⟨s.vi.unique left,s.vj.unique right⟩
  have t0 : min i j ≤ δ p := by
    apply (two p).bound_iff.mp
    apply ((s.vj.bound.mono (min_le_right i j)).sub
      (s.vi.bound.mono (min_le_left i j))).congr
    ring
  rcases min_choice i j with u|u
  · exact .inl ⟨by linarith,by linarith [s.two0]⟩
  · exact .inr (.inl ⟨by linarith,by linarith [s.two0]⟩)

theorem zero_depth (e : 0 < v) : 3 ≤ v := by
  have t0 := s.integral
  have a : VBound p.val (4:PadicAlgCl p.val) 0 :=
    (four p).bound.mono (by linarith [s.two0])
  have b : VBound p.val (12:PadicAlgCl p.val) 0 := by
    simpa only [Nat.cast_ofNat] using vint p 12
  have d : VBound p.val (3:PadicAlgCl p.val) 0 :=
    (three p).bound.mono (marks p).2.1
  have r : VExact p.val (-8*w) 0 := by
    convert ((two p).pow 3).neg.mul (root_val s.root) using 1 <;> norm_num [s.two0]
  have z : g=0 := by
    apply s.vg.unique
    rw [show G w t = -8*w+(4*t^2+12*w*t+3)*t by unfold G; ring]
    have u := ((vprod a (vsq t0)).add (vprod (vprod b (root_int s.root)) t0)).add d
    exact r.add_of_lt (by simpa only [zero_add] using u.mul s.vt.bound) e
  rcases s.ord.right with k|k <;> linarith [s.cy]

theorem signed_depth (e : 0 < i+j) : 4 ≤ i+j := by
  have o : VBound p.val (1:PadicAlgCl p.val) 0 := VExact.one.bound
  have a : VBound p.val (4:PadicAlgCl p.val) 0 := by
    simpa only [Nat.cast_ofNat] using vint p 4
  have b : VBound p.val (7:PadicAlgCl p.val) 0 := by
    simpa only [Nat.cast_ofNat] using vint p 7
  have d : VBound p.val (16:PadicAlgCl p.val) 0 := by
    simpa only [Nat.cast_ofNat] using vint p 16
  have r : VExact p.val (162:PadicAlgCl p.val) 0 := by
    convert (two p).mul ((three p).pow 4) using 1 <;> norm_num [s.two0,s.three0]
  have q : VBound p.val (H (-w) t) 0 :=
    ((vprod a (vsq s.integral)).sub (vprod (vprod b (root_int s.root).neg) s.integral)).add a
  have h0 : h=0 := by
    have z := s.vh.bound.mul q
    rw [add_zero] at z
    have h1 : VExact p.val (H w t * H (-w) t) 0 := by
      rw [show H w t*H (-w) t = 162+(t-1)*(t+1)*(16*(t^2-1)+162) by
        unfold H; linear_combination -49*t^2*s.root]
      have g0 := (vprod d ((vsq s.integral).sub o)).add r.bound
      exact r.add_of_lt (by simpa only [add_zero] using (s.vi.mul s.vj).bound.mul g0) e
    linarith [s.units,h1.bound_iff.mp z]
  rcases s.ord.high with k|k <;> linarith [s.cz]

end Clean

end Harmonic
