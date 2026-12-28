/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import OrderBound.Dyadic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The common payment for a single quartic root, including the primes of the denominator. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace OrderBound
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {p : Nat.Primes} {X Y Z : ℤ} {B : PadicAlgCl p.val} {r : PadicAlgCl p.val}
  {l a b c d e : ℝ}

def claim (X Y Z : ℤ) (p : Nat.Primes) (c b e : ℝ) :=
  if ν p Z = 0 then Middle.target true p X Y c b e - (19/36)*c
  else -γ p/2 - (19/36)*c + (2/3)*b

private theorem pole (s : Problem X Y Z)
    (h : Side p B r 0 (baseVal p X Z) l c a b d)
    (hz : 145 ≤ ν p Z) :
    shade c ≤ cap Z p ∧ hex.Local p q r (claim X Y Z p c b e - shade c) := by
  have z : ν p Z ≠ 0 := by linarith
  have u := (s.zunit p z).1
  obtain ⟨de,ga,top⟩ := marks p
  have neg : baseVal p X Z = 4*δ p-ν p Z := by rw [baseVal,u]; ring
  have left : baseVal p X Z < 3*δ p := by linarith
  have hl := h.rule.pole left
  have cut : baseVal p X Z < 0 := by linarith
  rw [claim,ite_eq_right z]
  by_cases hc : c < 0
  · obtain ⟨ha,hb,hd,hx⟩ := h.leftPole hc
    have j : JExact r c (c-(1+δ p)) := by
      apply h.direct <;> first | rw [min_eq_left hc.le]; linarith | linarith
    have idle : hex.Local p q r (-γ p/2) := by
      apply Local.inactive j (by linarith)
      rw [abs_of_neg hc]
      by_cases h3 : p.val = 3 <;> norm_num [vd,wild,n,γ,h3] <;> linarith
    rw [shade,min_eq_left (by linarith : 5/36*c ≤ -(19/36)*c),cap]
    exact ⟨by linarith,idle.mono (by linarith)⟩
  have high : γ p < c := by
    by_contra! hh
    exact cut.not_ge (h.middle (le_of_not_gt hc) hh).2.2.2
  obtain ⟨ha,hb,hd,hx⟩ := h.rightPole high
  have j : JExact r c (c-(1+δ p+γ p)) := by
    apply h.direct <;> first | rw [min_eq_right (le_of_not_gt hc)]; linarith | linarith
  have idle : hex.Local p q r (-γ p/2) := by
    apply Local.inactive j (by linarith)
    rw [abs_of_nonneg (le_of_not_gt hc)]
    by_cases h3 : p.val = 3 <;> norm_num [vd,wild,n,γ,h3] <;> linarith
  rw [shade,min_eq_right (by linarith : -(19/36)*c ≤ 5/36*c),cap]
  exact ⟨by linarith,idle.mono (by linarith)⟩

theorem point (s : Problem X Y Z) (f : Fiber (branch (PadicAlgCl p.val) X Z) r) :
    shade (padVal r) ≤ cap Z p ∧
    hex.Local p q r (claim X Y Z p (padVal r) (padVal (r-1)) (padVal (r+1)) - shade (padVal r)) := by
  obtain ⟨l,hl,j⟩ := branch_rule s p
  obtain ⟨k,hk,v⟩ := branch_rule s.swap p
  obtain ⟨a,d,h,w⟩ := sides s.branches f hl hk j v
  rcases s.orderZ p with hz|hz
  · have x : baseVal p X Z = 4*δ p + ν p X := by rw [baseVal,hz,sub_zero]
    have y : baseVal p Y Z = 4*δ p + ν p Y := by rw [baseVal,hz,sub_zero]
    have de := (marks p).1
    have lo : 0 ≤ padVal r := by
      by_contra! bad
      linarith [(h.leftPole bad).2.2.2,nonneg p X]
    have hi : padVal r ≤ γ p := by
      by_contra! bad
      linarith [(h.rightPole bad).2.2.2,nonneg p X]
    rw [claim,ite_eq_left hz,shade,min_eq_right (by linarith : -(19/36)*padVal r ≤ 5/36*padVal r),
      cap,hz]
    refine ⟨by linarith,?_⟩
    suffices t : hex.Local p q (orient true r)
        (Middle.target true p X Y (padVal r) (padVal (r-1)) (padVal (r+1))) by
      exact t.mono (by linarith)
    rcases delta_cases p with one|one
    · exact Middle.odd h w one (by linarith) (by linarith)
        (s.orderX p) (s.swap.orderX p) lo hi true
    · have hp : p.val = 2 := by simpa [δ] using one
      have g : γ p = 0 := by norm_num [γ,hp]
      have eq : padVal r = 0 := by linarith
      rw [eq] at h w ⊢
      exact Middle.even h w one
        (by rcases s.orderX p with a|a <;> [left;right] <;> linarith)
        (by rcases s.swap.orderX p with a|a <;> [left;right] <;> linarith) true
  · exact pole s h hz

end OrderBound
