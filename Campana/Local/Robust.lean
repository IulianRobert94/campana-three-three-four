/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Local.Degree
public import Campana.Local.Directions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! An arbitrary relative differentiation loss B costs just B outside 2 and 3. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LocalJet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

namespace Mode
variable {p : Nat.Primes} {x : PadicAlgCl p.val} {B : ℝ} (a : Mode)

private theorem collision (a : x-1≠0) (b : x+1≠0) :
    min (max 0 (padVal (x-1))) (max 0 (padVal (x+1))) ≤ δ p := by
  apply min_le_iff.mpr
  have t : min (padVal (x-1)) (padVal (x+1)) ≤ δ p := by
    apply (two p).bound_iff.mp
    apply (((vExact_padVal b).bound.mono (min_le_right ..)).sub
      ((vExact_padVal a).bound.mono (min_le_left ..))).congr
    ring
  exact (min_le_iff.mp t).imp (max_le (marks p).1) (max_le (marks p).1)

theorem charge_aux (lo : 1 ≤ B) (b : x-1≠0) (d : x+1≠0)
    (hm : JExact (x-1) (padVal (x-1)) (padVal (x-1)-B))
    (hp : JExact (x+1) (padVal (x+1)) (padVal (x+1)-B))
    (inactive : a.geo.Local p a.q x (-B-(δ p+γ p))) :
    a.geo.Local p a.q x (a.reward x - (B + 3.1*(δ p+γ p))) := by
  let i := padVal (x-1)
  let j := padVal (x+1)
  have c := collision b d
  change min (max 0 i) (max 0 j) ≤ δ p at c
  have g := (marks p).2.1
  have n := (marks p).1
  change a.geo.Local p a.q x (a.first*max 0 i+a.second*max 0 j - (B+3.1*(δ p+γ p)))
  by_cases z : 0 < max (max 0 i) (max 0 j)
  · rcases le_total (max 0 j) (max 0 i) with h|h
    · rw [min_eq_right h] at c
      rw [max_eq_left h] at z
      have u : 0 < i := by rw [max_def] at z; split at z <;> linarith
      have e : a.second * max 0 j ≤ 0.4*δ p := mul_le_mul a.coeff.2.2.2 c (le_max_left ..) (by norm_num)
      rw [max_eq_right u.le]
      have r : a.geo.Local p a.q x (i*a.first-B-2.4*(δ p+γ p)) :=
        a.near true (i:=i) (B:=B) hm u lo
      exact r.mono (by linarith)
    · rw [min_eq_left h] at c
      rw [max_eq_right h] at z
      have u : 0 < j := by rw [max_def] at z; split at z <;> linarith
      have e : a.first * max 0 i ≤ 0.7*δ p := mul_le_mul a.coeff.2.2.1 c (le_max_left ..) (by norm_num)
      rw [max_eq_right u.le]
      have v : JExact (x-ε false) j (j-B) := by
        rw [ε,ite_eq_right (by decide : ¬ false=true),sub_neg_eq_add]
        exact hp
      have r : a.geo.Local p a.q x (j*a.second-B-2.4*(δ p+γ p)) :=
        a.near false v u lo
      exact r.mono (by linarith)
  have v0 := max_le_iff.mp (le_of_not_gt z)
  rw [le_antisymm v0.1 (le_max_left ..),le_antisymm v0.2 (le_max_left ..),mul_zero,mul_zero]
  exact inactive.mono (by linarith)

theorem charge (h : Control x B) (lo : 1 ≤ B)
    (u : x≠0) (b : x-1≠0) (d : x+1≠0) :
    a.geo.Local p a.q x (a.reward x - (B + 3.1*(δ p+γ p))) := by
  apply a.charge_aux lo b d (h.minus (vExact_padVal b)) (h.plus (vExact_padVal d))
  apply Local.inactive (h.ordinary (vExact_padVal u)) (by linarith)
  have e := a.geometry p true
  exact le_min (by linarith) (by linarith [show 0 ≤ |padVal x|/(a.geo.n:ℝ) by positivity])

end Mode

end LocalJet
