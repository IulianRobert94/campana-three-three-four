/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Harmonic.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! At good primes the flag estimate has no loss. The remaining costs are explicit. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open LocalJet.Mode (cubic)
open Campana (Primitive)
variable {X Y Z : ℤ} {p : Nat.Primes} {w t c : PadicAlgCl p.val}
  {v i j f g h y : ℝ}
variable {b : PadicAlgCl p.val} {U : ℕ}

theorem paid (both : Bool) (s : Primitive U X Y Z) (f : Point X Y Z w t c)
    (l : δ p=0) (m : γ p=0) (n : ¬ p.val ∣ U) : Paid (select both t) := by
  have t0 := (f.factors s.toData).1
  have u := vExact_padVal t0
  rcases le_or_gt 0 (padVal t) with g|g
  · obtain ⟨_,_,_,_,_,_,_,a⟩ := f.values s.toData (u.bound.mono g)
    have k := Clean.mk a (s.regular p n) l m
    cases both
    · exact k.direct
    · exact k.alternate.1
  obtain ⟨v0,_,_,_,_,_,_,a⟩ := (f.reciprocal s.toData t0).values s.swap.toData
    (u.inv.bound.mono (by linarith))
  have k := Clean.mk a (s.swap.regular p n) l m
  cases both
  · have d : 0 < v0 := by linarith [a.vt.unique u.inv]
    change Paid t
    simpa only [inv_inv] using k.opposite d
  · change Paid (flip t)
    simpa only [flip_inv t0,neg_neg] using k.alternate.2

private theorem budget_le (p : Nat.Primes) :
    LocalJet.budget 20 p ≤ 2+3*δ p+γ p := by
  unfold LocalJet.budget δ γ
  have two := p.property.two_le
  by_cases a : p.val = 2
  · rw [a,show Nat.log 2 20 = 4 by decide +kernel]
    norm_num
  by_cases b : p.val = 3
  · rw [b,show Nat.log 3 20 = 2 by decide +kernel]
    norm_num
  have c : 5 ≤ p.val := by
    have d : p.val ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ p.property)
    omega
  rw [ite_eq_right a,ite_eq_right b]
  have z : Nat.log p.val 20 < 2 := Nat.log_lt_of_lt_pow (by decide)
    (lt_of_lt_of_le (by decide : 20 < 5^2) (Nat.pow_le_pow_left c 2))
  have b0 : (Nat.log p.val 20:ℝ) ≤ 1 := by exact_mod_cast (show Nat.log p.val 20 ≤ 1 by omega)
  linarith

def pay (U : ℕ) (p : Nat.Primes) (t : PadicAlgCl p.val) :=
  cubic.reward t - (8.1*δ p + 6.1*γ p + 2*ν p U) - (11*δ p+21*γ p)/15

theorem local_point (both : Bool) (s : Primitive U X Y Z) (f : Point X Y Z w t c)
    (ctrl : LocalJet.Control (select both t) (LocalJet.budget 20 p)) (e : c*b^10=1) :
    hex.Local p 4 (select both t)
      (pay U p (select both t)-hex.padMin (num both t*b) (den both t*b)) ∧
      hex.padMin (num both t*b) (den both t*b) ≤ δ p := by
  obtain ⟨up,lo⟩ := scaled both s f e
  refine ⟨?_,up⟩
  have n0 := nonneg p U
  have d0 := (marks p).1
  have g0 := (marks p).2.1
  unfold pay
  by_cases z : δ p = 0 ∧ γ p = 0 ∧ ¬ p.val ∣ U
  · have a := paid both s f z.1 z.2.1 z.2.2
    exact Local.mono a (by linarith)
  have bd : 1 ≤ δ p+γ p+ν p U := by
    rcases delta_cases p with d|d
    · have h : γ p=0 ∨ γ p=1 := by unfold γ; split <;> simp
      rcases h with g|g
      · have u := not_not.mp (fun h => z ⟨d,g,h⟩)
        linarith [Campana.FullAway.cost s.pos u]
      · linarith
    · linarith
  obtain ⟨u,v0,q,_⟩ := f.factors s.toData
  obtain ⟨nx,nb,nd⟩ := select_avoid both u v0 q
  have w0 := cubic.charge ctrl (by unfold LocalJet.budget; simp) nx
    (sub_ne_zero.mpr nb) (by rwa [← sub_neg_eq_add,sub_ne_zero])
  exact w0.mono (by linarith only [lo,bd,budget_le p])

end Harmonic
