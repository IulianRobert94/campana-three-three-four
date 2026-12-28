/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Depth
public import Campana.Local.Robust
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Clean primes see the full minimum depth. Omitted primes may use a flat price. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open LocalJet (Mode)
variable {s : Spec} {m : Chart} {r : Cover} {X Y Z : ℤ} {p : Nat.Primes} {w t c : PadicAlgCl p.val}
  {v i j f g h q a b d e y : ℝ}
variable {A : Mode} {U : ℕ}

namespace Site
variable (u : Site s m p X Y Z w t c v i j f g h q a b d e y)
include u

theorem inactive (fit : Suitable A s) (hf : s.fee p=0)
    (reg : Orders s p X Y Z ∨ 1 ≤ ν p U) :
    A.geo.Local p A.q t (-ν p U) ∧ A.geo.Local p A.q t⁻¹ (-ν p U) := by
  have hr := u.units.1
  have hu := nonneg p U
  have nn : 0 ≤ v/(A.geo.n:ℝ) := by positivity
  have l := fit.clear u.shape hf
  have geom := A.geometry p true
  have ja : JExact t v (v-(v/(A.geo.n:ℝ)+ν p U)) :=
    (u.jet_v_aux fit _ hu reg).mono (by linarith)
  constructor
  · apply Local.inactive ja (by linarith)
    rw [abs_of_nonneg hr]
    exact le_min (by linarith) (by linarith)
  · apply Local.inactive ja.inv_loss (by linarith)
    rw [abs_neg,abs_of_nonneg hr]
    exact le_min (by linarith) (by linarith)

theorem paid (fit : Suitable A s) (hf : s.fee p=0)
    (reg : Orders s p X Y Z ∨ 1 ≤ ν p U) : A.geo.Local p A.q t (A.reward t-ν p U) := by
  have hw := fit.clear u.shape hf
  have init := (u.inactive fit hf reg).1
  have nn := nonneg p U
  have hi := u.units.2.1
  have hj := u.units.2.2.1
  rcases reg with he|hu
  · rw [Mode.reward,u.vi.padVal,u.vj.padVal,max_eq_right hi,max_eq_right hj]
    by_cases h0 : 0 < i+j
    · have h1 := u.depth_good he hf h0
      have h2 : (A.depthMin:ℝ) ≤ s.k := by exact_mod_cast fit.high
      have low := u.collision
      have two := u.shape.two p
      rcases min_choice i j with z|z
      · have d : JBound (t-ε false) j (j-1) := by
          rw [ε,ite_eq_right (by decide : ¬ false=true),sub_neg_eq_add]
          exact u.jet_j.bound.mono le_rfl (by linarith)
        have g := A.standard false hw (by linarith) d
        rw [show i=0 by linarith, mul_zero,zero_add]
        exact g.mono (by simp only [Mode.value,Bool.false_eq_true,ite_false]; linarith)
      · have d : JBound (t-ε true) i (i-1) := u.jet_i.bound.mono le_rfl (by linarith)
        have g := A.standard true hw (by linarith) d
        rw [show j=0 by linarith, mul_zero,add_zero]
        exact g.mono (by simp only [Mode.value,ite_true]; linarith)
    rw [show i=0 by linarith,show j=0 by linarith,mul_zero,mul_zero,add_zero,zero_sub]
    exact init
  have ne := u.factors u.rel
  have d0 := A.charge_aux (p:=p) hu ne.2.1 ne.2.2.1
    (by rw [u.vi.padVal]; exact u.jet_i.mono (by linarith))
    (by rw [u.vj.padVal]; exact u.jet_j.mono (by linarith))
    (by rw [hw,sub_zero]; exact init)
  rwa [hw,mul_zero,add_zero] at d0

end Site

end Atlas
