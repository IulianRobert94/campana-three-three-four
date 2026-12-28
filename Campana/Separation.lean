/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FixedGap.Profiles
public import OAI.NumberTheory.Beal.Numerics
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Brocard.Large
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The pair of conjugate ratios has a negative finite cap over a large denominator. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Limits
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Real
open FixedGap.TwoPoints (Orders depth_control level distinct)
variable {X Y Z : ℤ} {p : Nat.Primes} {M : ℝ}
variable {u : PadicAlgCl p.val} {s t : ℝ}

structure Deep (X Y Z : ℤ) : Prop extends Orders X Y Z where
  high (p : Nat.Primes) : ν p Z = 0 ∨ 145 ≤ ν p Z

def tariff (Z : ℤ) : ℝ := if 2 ∣ Z.natAbs then 0 else 1

theorem tariff_nonneg (Z : ℤ) : 0 ≤ tariff Z := by
  unfold tariff
  split <;> norm_num

def gain (Z : ℤ) (p : Nat.Primes) : ℝ :=
  0.03329*ν p Z - tariff Z*δ p - γ p/2

def limit (Z : ℤ) (p : Nat.Primes) : ℝ := δ p - ν p Z/3

private theorem score_short :
    0.73325 ≤ score level (hex.weightLog true) 1 (69/70) := by
  simp [level,score,weightLog]
  beal_num

theorem major_gap (h : Lift X Y Z u) (d : Data X Y Z)
    (ht : VExact p.val (1-u) t) (hs : VExact p.val (1+u) s) (hz : 145 ≤ ν p Z) :
    ∃ g, hex.Local p level ((1+u)/(u-1)) g ∧
      min s t ≤ -ν p Z/2 ∧
      gain Z p ≤ g+2/3*min s t := by
  have hp := (marks p).1
  obtain ⟨_,a,eq⟩ := depth_control h d ht hs
  have hx := (d.primitive p).resolve_right (by linarith)
  have st : t=s := by
    rcases a with v|v
    · exact v
    · linarith [min_le_left t s,min_le_right t s]
  have v := h.coarseJet d ht
  rw [min_eq_left (by linarith : t ≤ 0)] at v
  have w := (JExact.two_of (two p)).neg
  have w' : JExact (-2:PadicAlgCl p.val) (δ p) (δ p-(1+δ p)) := w.mono (by linarith)
  have e := w'.div_loss v
  rw [show -2/(1-u) = (1+u)/(u-1)-1 by
    have ne := ht.ne
    rw [show u-1 = -(1-u) by ring]
    field_simp
    ring] at e
  have le : JBound ((1+u)/(u-1)-1) (ν p Z/2) (ν p Z/2-1) :=
    e.bound.mono (by linarith) (by linarith)
  refine ⟨0.73325*(ν p Z/2)-γ p/2,?_,?_,?_⟩
  · apply Local.scaled true (ν p Z/2-2*γ p) (69/70) 0.73325 le _ _
      (by norm_num) (by norm_num) _ _ score_short
    all_goals by_cases h3 : p.val = 3 <;> norm_num [vd,vf,depth,wild,n,γ,h3] <;> linarith
  · rw [min_eq_left st.ge]; linarith
  · rw [min_eq_left st.ge]
    unfold gain
    linarith [mul_nonneg (tariff_nonneg Z) hp]


theorem at_pair (s : Data X Y Z) (h : Lift X Y Z u) (o : Deep X Y Z) :
    ∃ g, hex.Local p level ((1+u)/(u-1)) g ∧
      hex.padMin (1+u) (u-1) ≤ limit Z p ∧ gain Z p ≤ g+hex.padMin (1+u) (u-1) := by
  rcases o.high p with n|n
  · have a : limit Z p = δ p := by simp [limit,n]
    have b : gain Z p = TwoPoints.pay Z p := by
      by_cases dh : 2 ∣ Z.natAbs
      · have ne : p.val ≠ 2 := by
          intro e
          have l := (Nat.prime_two.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr s.hz)).mp dh
          rw [ν,e] at n
          norm_cast at n
          omega
        simp [gain,TwoPoints.pay,n,δ,ne]
      simp [gain,TwoPoints.pay,n,tariff,dh]
    rw [a,b]
    exact TwoPoints.branch s h o.toOrders
  obtain ⟨a,b⟩ := distinct s h
  have ht := vExact_padVal a
  have hs := vExact_padVal b
  have eq : padVal (u-1) = padVal (1-u) := by rw [← neg_sub,ht.neg.padVal]
  obtain ⟨g,bg,cg,dg⟩ := major_gap h s ht hs n
  refine ⟨g,bg,?_,?_⟩ <;> norm_num only [padMin,Shape.n,Nat.cast_ofNat,eq]
  · unfold limit; linarith only [cg,(marks p).1]
  · exact dg

end Limits
