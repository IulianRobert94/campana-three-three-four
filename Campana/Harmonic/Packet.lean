/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Harmonic.Contacts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Summation over the ten roots for either pair of marked points. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Real
open LocalJet.Mode (cubic)
open Campana (Primitive)
variable {X Y Z : ℤ} {w : Qbar} {r b c : Fin 10 → Qbar} {p : Nat.Primes}
variable {U : ℕ}

def finiteGain (U : ℕ) (I J : ℤ) (p : Nat.Primes) : ℝ :=
  (0.546*ν p I+0.254*ν p J-96*δ p-75*γ p-20*ν p U)/10

theorem finite_sum (U : ℕ) (I J : ℤ) : HasPrimeSum (finiteGain U I J)
    ((0.546*log I.natAbs+0.254*log J.natAbs-96*log 2-75*log 3-20*log U)/10) := by
  have v : HasPrimeSum (fun p => ν p U) (log U) := by
    have d := HasPrimeSum.factorization (U:ℤ).natAbs
    rw [Int.natAbs_natCast] at d
    exact d
  exact ((((((HasPrimeSum.factorization I.natAbs).const_mul 0.546).add
    ((HasPrimeSum.factorization J.natAbs).const_mul 0.254)).sub
    (HasPrimeSum.two.const_mul 96)).sub (HasPrimeSum.three.const_mul 75)).sub
    (v.const_mul 20)).div_const 10

theorem packet (both : Bool) (s : Primitive U X Y Z) (f : Fibre w (X:Qbar) Z r)
    (t : ∀ i, Point X Y Z w (r i) (c i)) (g : ∀ i, c i*(b i)^10=1)
    (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) :
    ∃ d : Fin 10 → ℝ, (∀ i, hex.Local p 4
        (σ (num both (r i)*b i)/σ (den both (r i)*b i)) (d i) ∧
        hex.padMin (σ (num both (r i)*b i)) (σ (den both (r i)*b i)) ≤ δ p) ∧
      (Fintype.card (Fin 10) : ℝ)*finiteGain U (mark both X Z) (mark both Y Z) p ≤
        ∑ i, (d i + hex.padMin (σ (num both (r i)*b i)) (σ (den both (r i)*b i))) := by
  refine ⟨fun i => pay U p (σ (select both (r i)))-
    hex.padMin (σ (num both (r i)*b i)) (σ (den both (r i)*b i)),?_,?_⟩
  · intro i
    have gg : σ (c i)*(σ (b i))^10=1 := by rw [← map_pow,← map_mul,g i,map_one]
    have ctr := control both s.hx f.root (f.over i) σ
    rw [select_map] at ctr
    have a := local_point both s ((t i).map σ) ctr gg
    rw [← map_div₀,ratio both _ (scale_ne (g i))]
    simpa only [map_mul,num_map,den_map,select_map] using a
  · obtain ⟨x,y⟩ := contacts s.toData f σ both
    simp only [sub_add_cancel,pay,LocalJet.Mode.reward,LocalJet.Mode.first,LocalJet.Mode.second,
      finiteGain,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    linarith only [x,y,(marks p).1]

end Harmonic
