/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Orders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! At primes away from the single denominator, a positive depth at either sign is at least the first multiplicity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {s : Spec} {m : Chart} {r : Cover} {X Y Z : ℤ} {p : Nat.Primes} {w t c : PadicAlgCl p.val}
  {v i j f g h q a b d e y : ℝ}

namespace Site
variable (u : Site s m p X Y Z w t c v i j f g h q a b d e y)
include u

theorem collision : min i j ≤ δ p := by
  apply (two p).bound_iff.mp
  apply ((u.vj.bound.mono (min_le_right i j)).sub (u.vi.bound.mono (min_le_left i j))).congr
  ring

theorem depth_good (reg : Orders s p X Y Z) (hp : s.fee p=0) (hn : 0 < i+j) : (s.k:ℝ) ≤ i+j := by
  have w0 := u.root.integral
  have t0 := Campana.vsq u.integral
  have occ : VBound p.val (t^2-1) (i+j) := by
    apply (u.vi.mul u.vj).bound.congr
    ring
  have v0 : v=0 := by
    have a0 := VExact.one.add_of_lt occ hn
    rw [add_sub_cancel] at a0
    have h0 := (u.vt.pow 2).unique a0
    rw [Nat.cast_ofNat] at h0
    linarith
  obtain ⟨z,vz,z0,zd⟩ := u.ok.one.order u.shape u.root
  rw [Row.value_atInt,Int.cast_one,show z=0 by linarith] at vz
  have q0 := m.F.diff w0 t0 VExact.one.bound occ
  have f0 : f = 0 := by
    have a0 := vz.add_of_lt q0 hn
    rw [add_sub_cancel] at a0
    exact u.vf.unique a0
  have d0 := u.first_order
  rw [v0,f0,mul_zero,mul_zero,mul_zero,add_zero,add_zero] at d0
  obtain ⟨ha,hb,_⟩ := u.co
  obtain ⟨hy,hz⟩ := u.common
  rcases reg.left with x|x <;> linarith

end Site

end Atlas
