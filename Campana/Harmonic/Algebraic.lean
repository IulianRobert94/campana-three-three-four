/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Harmonic.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The original chart and its fractional linear transform lie in the same tower of degree at most twenty. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open IntermediateField Polynomial


theorem control (both : Bool) {A D : ℤ} {w t : Qbar} {p : Nat.Primes} (hx : A≠0)
    (hw : w^2= -2) (ht : pencil w (A:Qbar) D t = 0)
    (σ : Qbar →+* PadicAlgCl p.val) :
    LocalJet.Control (σ (select both t)) (LocalJet.budget 20 p) := by
  let L := ℚ⟮w⟯
  have int : IsIntegral ℚ w := (Algebra.IsAlgebraic.isAlgebraic w).isIntegral
  let _ := IntermediateField.adjoin.finiteDimensional int
  let _ : NumberField L := NumberField.mk
  have g : aeval w ((X:ℚ[X])^2-(-2)) = 0 := by
    rw [map_sub,map_pow,aeval_X,map_neg,map_ofNat,hw,sub_self]
  have gg : ((X:ℚ[X])^2-(-2)).natDegree = 2 := by compute_degree!
  have gn : ((X:ℚ[X])^2-(-2)) ≠ 0 := by
    intro e
    rw [e,natDegree_zero] at gg
    contradiction
  have rnk : Module.finrank ℚ L ≤ 2 := (LocalJet.rank_one gn g).trans gg.le
  let b := AdjoinSimple.gen ℚ w
  have br : b^2= -2 := by
    apply (algebraMap L Qbar).injective
    rw [map_pow,map_neg,map_ofNat]
    exact hw
  have z : (A:L) ≠ 0 := by exact_mod_cast hx
  have hb := top b (A:L) (D:L)
  have f : poly b (A:L) D ≠ 0 := by
    intro e
    exact mul_ne_zero z (leading_ne br) (by rw [← hb.2,e,coeff_zero])
  have e : aeval t (poly b (A:L) D) = 0 := by
    simp only [poly,pencil,Harmonic.A,Harmonic.C,F,H,map_add,map_mul,map_sub,map_pow,aeval_X,
      map_one,map_ofNat,aeval_C,map_intCast]
    exact ht
  have it : IsIntegral L t := IsAlgebraic.isIntegral (show IsAlgebraic L t from ⟨_,f,e⟩)
  let _ := IntermediateField.adjoin.finiteDimensional it
  let _ := FiniteDimensional.trans ℚ L L⟮t⟯
  let _ : NumberField L⟮t⟯ := NumberField.mk
  have d : Module.finrank ℚ L⟮t⟯ ≤ 20 := by
    rw [← Module.finrank_mul_finrank ℚ L L⟮t⟯]
    exact (Nat.mul_le_mul rnk ((LocalJet.rank_one f e).trans hb.1)).trans (by decide)
  have hc := LocalJet.control_field (σ.comp (algebraMap L⟮t⟯ Qbar)) d
    (select both (AdjoinSimple.gen L t))
  rw [RingHom.comp_apply,select_map] at hc
  exact hc

end Harmonic
