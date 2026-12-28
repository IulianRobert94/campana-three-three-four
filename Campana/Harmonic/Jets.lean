/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Harmonic.Implicit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! All three simple marked coordinates retain a unit jet at order zero and lose at most one otherwise. -/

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

namespace Clean
variable (s : Clean p X Y Z w t c v i j f g h y)
include s

theorem base : JExact t v 0 := by
  refine ⟨s.vt,fun J => ?_⟩
  let k := depthSum v i j f g h
  obtain ⟨a,b,c0,d,e,l⟩ := s.units
  have eq : k=v+i+j+f+g+h := rfl
  have nn : 0 ≤ k := by linarith
  have t0 := Taylor.self J le_rfl s.integral
  have o := Taylor.one J (le_refl (0:ℝ))
  have ti : Taylor J (t-1) (J.D t) 0 0 := by simpa only [sub_zero] using t0.sub o
  have tj : Taylor J (t+1) (J.D t) 0 0 := by simpa only [add_zero] using t0.add o
  have r := s.assemble t0 (Taylor.self J nn s.vt.bound)
    (ti.promote s.vi (by linarith) b) (tj.promote s.vj (by linarith) c0) (by linarith)
  have f1 : ν p X = 0 ∨ 1 ≤ k :=
    s.ord.left.imp_right (fun _ => by linarith [s.cx])
  have f2 : ν p Y = 0 ∨ 1 ≤ k :=
    s.ord.right.imp_right (fun _ => by linarith [s.cy])
  have f3 : ν p Z = 0 ∨ 1 ≤ k :=
    s.ord.high.imp_right (fun _ => by linarith [s.cz])
  simpa only [show k=depthSum v i j f g h by rfl,sub_self] using s.implicit r f1 f2 f3

theorem at_zero : JExact t v (v-1) := by
  refine ⟨s.vt,fun J => ?_⟩
  let k := depthSum v i j f g h-v+1
  obtain ⟨a,b,c0,d,e,l⟩ := s.units
  have eq : k=v+i+j+f+g+h-v+1 := rfl
  have nn : 1 ≤ k := by linarith
  have t0 := Taylor.self J le_rfl s.integral
  have o := Taylor.one J (le_refl (0:ℝ))
  have ti : Taylor J (t-1) (J.D t) 0 0 := by simpa only [sub_zero] using t0.sub o
  have tj : Taylor J (t+1) (J.D t) 0 0 := by simpa only [add_zero] using t0.add o
  have r : Sample J w t (J.D t) v i j f g h k := s.assemble t0
    (Taylor.self J (by linarith) s.vt.bound) (ti.promote s.vi (by linarith) b)
    (tj.promote s.vj (by linarith) c0) (by linarith)
  exact (s.implicit r (.inr nn) (.inr nn) (.inr nn)).mono (by unfold k; linarith)

theorem at_i : JExact (t-1) i (i-1) := by
  refine ⟨s.vi,fun J => ?_⟩
  let k := depthSum v i j f g h-i+1
  obtain ⟨a,b,c0,d,e,l⟩ := s.units
  have eq : k=v+i+j+f+g+h-i+1 := rfl
  have nn : 1 ≤ k := by linarith
  have o := Taylor.one J (le_refl (0:ℝ))
  have t0 : Taylor J t (J.D (t-1)) 0 0 := by
    have r := Taylor.self J le_rfl (s.vi.bound.mono b)
    simpa only [sub_add_cancel,add_zero] using r.add o
  have other : Taylor J (t+1) (J.D (t-1)) 0 0 := by
    simpa only [add_zero] using t0.add o
  have r : Sample J w t (J.D (t-1)) v i j f g h k :=
    s.assemble t0 (t0.promote s.vt (by linarith) a)
      (Taylor.self J (by linarith) s.vi.bound)
      (other.promote s.vj (by linarith) c0) (by linarith)
  exact (s.implicit r (.inr nn) (.inr nn) (.inr nn)).mono (by unfold k; linarith)

theorem at_j : JExact (t+1) j (j-1) := by
  refine ⟨s.vj,fun J => ?_⟩
  let k := depthSum v i j f g h-j+1
  obtain ⟨a,b,c0,d,e,l⟩ := s.units
  have eq : k=v+i+j+f+g+h-j+1 := rfl
  have nn : 1 ≤ k := by linarith
  have o := Taylor.one J (le_refl (0:ℝ))
  have t0 : Taylor J t (J.D (t+1)) 0 0 := by
    have r := Taylor.self J le_rfl (s.vj.bound.mono c0)
    simpa only [add_sub_cancel_right,sub_zero] using r.sub o
  have other : Taylor J (t-1) (J.D (t+1)) 0 0 := by
    simpa only [sub_zero] using t0.sub o
  have r : Sample J w t (J.D (t+1)) v i j f g h k :=
    s.assemble t0 (t0.promote s.vt (by linarith) a)
      (other.promote s.vi (by linarith) b)
      (Taylor.self J (by linarith) s.vj.bound) (by linarith)
  exact (s.implicit r (.inr nn) (.inr nn) (.inr nn)).mono (by unfold k; linarith)

theorem unit_i : JExact (t-1) i 0 := by
  simpa only [min_self] using (s.base.bound.sub_min JExact.one.bound).exact s.vi

theorem unit_j : JExact (t+1) j 0 := by
  simpa only [min_self] using (s.base.bound.add_min JExact.one.bound).exact s.vj

end Clean

end Harmonic
