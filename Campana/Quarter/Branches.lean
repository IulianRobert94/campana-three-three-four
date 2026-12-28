/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Quarter.Contact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Three local cases for the two square roots. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Quarter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {X Y Z : ℤ} {p : Nat.Primes} {u t r : PadicAlgCl p.val} {c m k d a rate : ℝ}

theorem split (s : Data X Y Z) (h : Lift X Y Z u)
    (ht : t^2=(1-u)/2) (hr : r^2=(1+u)/2)
    (hz : ν p Z = 0) (hx : Tier rate (ν p X))
    (a : VExact p.val (1-u) (ν p X-δ p)) :
    paid p t (-3*δ p) ∧ paid p r (rate*ν p X-7.7*δ p) := by
  have up := (two p).two_le
  have lo := hx.low
  have j := h.factors s a (by linarith) (by linarith)
  have f := j.div_loss (JExact.two_of (two p))
  rw [← ht,show ν p X-δ p-δ p=ν p X-2*δ p by ring] at f
  refine ⟨central hx.low f,side hx ?_⟩
  rw [show r^2-1=-(t^2) by rw [ht,hr]; ring]
  exact f.neg

theorem zero (s : Data X Y Z) (h : Lift X Y Z u)
    (ht : t^2=(1-u)/2) (hr : r^2=(1+u)/2)
    (hz : ν p Z = 0) (hx : Tier rate (ν p X)) :
    ∃ a b, paid p t a ∧ paid p r b ∧ rate*ν p X-10.7*δ p ≤ a+b := by
  obtain ⟨f,g⟩ := TwoPoints.distinct s h
  have j := vExact_padVal f
  have k := vExact_padVal g
  obtain ⟨sm,fl,mass⟩ := TwoPoints.depth_control h s j k
  have up := (two p).two_le
  have lo := hx.low
  have e : min (padVal (1-u)) (padVal (1+u)) = δ p := by
    rcases fl with q|q
    · rw [q,min_self] at sm; linarith
    · exact q
  rcases le_total (padVal (1+u)) (padVal (1-u)) with l|l
  · rw [min_eq_right l] at e
    rw [show padVal (1-u) = ν p X-δ p by linarith] at j
    obtain ⟨a,b⟩ := split s h ht hr hz hx j
    exact ⟨_,_,a,b,by linarith⟩
  · rw [min_eq_left l] at e
    rw [show padVal (1+u) = ν p X-δ p by linarith,← sub_neg_eq_add] at k
    obtain ⟨a,b⟩ := split s h.flip (by simpa only [sub_neg_eq_add] using hr)
      (by simpa only [← sub_eq_add_neg] using ht) hz hx k
    exact ⟨_,_,b,a,by linarith⟩

theorem unit (s : Data X Y Z) (h : Lift X Y Z u) (o : Limits.Deep X Y Z)
    (ht : t^2=(1-u)/2) (hz : ν p Z = 0) (hx : ν p X = 0) :
    paid p t (-9/2*δ p) := by
  obtain ⟨f,g⟩ := TwoPoints.distinct s h
  have j := vExact_padVal f
  have k := vExact_padVal g
  obtain ⟨_,fl,mass⟩ := TwoPoints.depth_control h s j k
  have d := (marks p).1
  have eq : padVal (1-u) = 0 := by
    rcases fl with a|a
    · linarith
    · linarith [min_le_left (padVal (1-u)) (padVal (1+u)),
        min_le_right (padVal (1-u)) (padVal (1+u))]
  rw [eq] at j
  have w := h.unitJet s hz
  have clean := tag_zero.mpr (show Clean p X Y Z from ⟨hz,o.x p,o.y p⟩)
  rw [toll_free clean,sub_zero] at w
  have b : JExact (1-u) 0 (0-δ p) :=
    ((JExact.one.bound.sub_min w).exact j).mono (le_min (by linarith) (by linarith))
  have a := square_pull b le_rfl ht
  have dn : (0-δ p)/2 ≤ 0 := by linarith
  apply (idle (d := -7/4*δ p) a (by linarith) (by linarith) ?_).mono
  · rw [min_eq_left dn]
    linarith
  · rw [abs_of_nonpos dn]
    linarith

theorem pole (s : Data X Y Z) (h : Lift X Y Z u)
    (ht : t^2=(1-u)/2) (hz : 145 ≤ ν p Z) :
    paid p t (-ν p Z/2-3*δ p) ∧
    square.padMin t 1 ≤ -ν p Z/4 ∧ square.padMin (-t) 1 ≤ -ν p Z/4 := by
  obtain ⟨f,g⟩ := TwoPoints.distinct s h
  have j := vExact_padVal f
  have k := vExact_padVal g
  obtain ⟨_,fl,mass⟩ := TwoPoints.depth_control h s j k
  have d := (marks p).1
  have hx := (s.primitive p).resolve_right (by linarith)
  have eq : padVal (1-u) = -ν p Z/2 := by
    rcases fl with a|a
    · linarith
    · linarith [min_le_left (padVal (1-u)) (padVal (1+u)),
        min_le_right (padVal (1-u)) (padVal (1+u))]
  rw [eq] at j
  have a := h.coarseJet s j
  rw [min_eq_left (by linarith : -ν p Z/2 ≤ 0)] at a
  have b := square_pull a (by linarith) ht
  have dn : (-ν p Z/2-δ p)/2 ≤ 0 := by linarith
  rw [pad_exact b.val,pad_exact b.neg.val,min_eq_left dn]
  refine ⟨?_,by linarith,by linarith⟩
  apply (idle (d := -δ p) b (by linarith) le_rfl ?_).mono
  · rw [min_eq_left dn]
    linarith
  · rw [abs_of_nonpos dn]
    linarith [(two p).two_le]

end Quarter
