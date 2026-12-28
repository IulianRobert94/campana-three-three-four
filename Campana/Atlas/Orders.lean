/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Activation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Three choices of origin give the relative derivative bounds for the parameter and both signs. -/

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

namespace Site
variable (u : Site s m p X Y Z w t c v i j f g h q a b d e y)
include u

theorem jet_v_aux {A : LocalJet.Mode} (fit : Suitable A s) (x : ℝ) (nn : 0 ≤ x)
    (allow : Orders s p X Y Z ∨ 1 ≤ x) :
    JExact t v ((v-v/(A.geo.n:ℝ))-4*s.fee p-x) := by
  refine ⟨u.vt,fun J => ?_⟩
  let k := total v i j f g h q-(v-v/(A.geo.n:ℝ))+2*s.fee p+x
  obtain ⟨hv,hi,hj,hf,hg,hh,hq⟩ := u.units
  have z := s.fee_nn p
  have eq : k = v+i+j+f+g+h+q-(v-v/(A.geo.n:ℝ))+2*s.fee p+x := rfl
  have nn1 : 0 ≤ v/(A.geo.n:ℝ) := by positivity
  have ka : 0 ≤ k := by linarith
  have o := Taylor.one J z
  have t0 : Taylor J t (J.D t) 0 (s.fee p) := by
    exact Taylor.self J z u.integral
  have ti : Taylor J (t-1) (J.D t) 0 (s.fee p) := by simpa only [sub_zero] using t0.sub o
  have tj : Taylor J (t+1) (J.D t) 0 (s.fee p) := by simpa only [add_zero] using t0.add o
  have a : Sample m J w t (J.D t) X Y Z y k :=
    u.assemble t0 (Taylor.self J (by linarith) u.vt.bound)
      (ti.promote u.vi (by linarith) hi)
      (tj.promote u.vj (by linarith) hj) (by linarith)
  have b : VBound p.val (J.D t) (total v i j f g h q - 2*s.fee p - k) := by
    rcases allow with reg|u0
    · obtain ⟨lx,ly,lz⟩ := u.activation fit reg (k-x) (by linarith)
      have ap {m : ℝ} (t : m=0 ∨ 1 ≤ k-x) : m=0 ∨ 1 ≤ k := t.imp_right fun h => by linarith
      exact u.implicit a (ap lx) (ap ly) (ap lz)
    · have h0 : 1 ≤ k := by linarith
      exact u.implicit a (.inr h0) (.inr h0) (.inr h0)
  apply b.mono
  unfold total
  linarith only [eq]

theorem jet_i : JExact (t-1) i (i-1-4*s.fee p) := by
  refine ⟨u.vi,fun J => ?_⟩
  let k := total v i j f g h q-i+1+2*s.fee p
  obtain ⟨hv,hi,hj,hf,hg,hh,hq⟩ := u.units
  have z := s.fee_nn p
  have eq : k = v+i+j+f+g+h+q-i+1+2*s.fee p := rfl
  have ka : 1 ≤ k := by linarith
  have o := Taylor.one J z
  have t0 : Taylor J t (J.D (t-1)) 0 (s.fee p) := by
    have b := Taylor.self J z (u.vi.bound.mono hi)
    simpa only [sub_add_cancel,add_zero] using b.add o
  have tj : Taylor J (t+1) (J.D (t-1)) 0 (s.fee p) := by simpa only [add_zero] using t0.add o
  have a : Sample m J w t (J.D (t-1)) X Y Z y k :=
    u.assemble t0 (t0.promote u.vt (by linarith) hv)
      (Taylor.self J (by linarith) u.vi.bound)
      (tj.promote u.vj (by linarith) hj) (by linarith)
  have b := u.implicit a (.inr ka) (.inr ka) (.inr ka)
  apply b.mono
  unfold total
  linarith only [eq]

theorem jet_j : JExact (t+1) j (j-1-4*s.fee p) := by
  refine ⟨u.vj,fun J => ?_⟩
  let k := total v i j f g h q-j+1+2*s.fee p
  obtain ⟨hv,hi,hj,hf,hg,hh,hq⟩ := u.units
  have z := s.fee_nn p
  have eq : k = v+i+j+f+g+h+q-j+1+2*s.fee p := rfl
  have ka : 1 ≤ k := by linarith
  have o := Taylor.one J z
  have t0 : Taylor J t (J.D (t+1)) 0 (s.fee p) := by
    have b := Taylor.self J z (u.vj.bound.mono hj)
    simpa only [add_sub_cancel_right,sub_zero] using b.sub o
  have ti : Taylor J (t-1) (J.D (t+1)) 0 (s.fee p) := by simpa only [sub_zero] using t0.sub o
  have a : Sample m J w t (J.D (t+1)) X Y Z y k :=
    u.assemble t0 (t0.promote u.vt (by linarith) hv)
      (ti.promote u.vi (by linarith) hi)
      (Taylor.self J (by linarith) u.vj.bound) (by linarith)
  have b := u.implicit a (.inr ka) (.inr ka) (.inr ka)
  apply b.mono
  unfold total
  linarith only [eq]

end Site

end Atlas
