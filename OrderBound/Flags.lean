/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import OrderBound.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Retain a positive term for each exponent reduced modulo three. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace OrderBound
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

def rate (s : Bool) : ℝ := if s then 0.54982 else 0.25070

def rem3 (p : Nat.Primes) (W : ℤ) : ℝ := (W.natAbs.factorization p.val % 3 : ℕ)

def weight (s : Bool) (p : Nat.Primes) (W : ℤ) : ℝ :=
  rate s + if δ p = 1 then 0 else 0.09*rem3 p W / ν p W

variable {p : Nat.Primes} {W : ℤ} {r : PadicAlgCl p.val} {m : ℝ}

theorem weight_two (s : Bool) (hp : δ p = 1) : weight s p W = rate s := by
  simp [weight,hp]

theorem rem_zero (h : ν p W = 0) : rem3 p W = 0 := by
  unfold ν at h
  norm_cast at h
  simp [rem3,h]

theorem rem_max : rem3 p W ≤ 2 := by
  unfold rem3
  norm_cast
  omega

theorem rem_cases (h : 3 ≤ ν p W) :
    rem3 p W = 0 ∨ (4 ≤ ν p W ∧ rem3 p W ≤ 1) ∨ (5 ≤ ν p W ∧ rem3 p W ≤ 2) := by
  unfold rem3 ν at *
  norm_cast at *
  omega

theorem weight_eq (s : Bool) (hp : δ p = 0) (W : ℤ) :
    weight s p W * ν p W = rate s * ν p W + 0.09*rem3 p W := by
  unfold weight
  rw [hp,ite_eq_right (by norm_num : (0:ℝ) ≠ 1),add_mul]
  by_cases z : ν p W = 0
  · simp [rem_zero z,z]
  rw [div_mul_cancel₀ _ z]

private theorem raw4 : 0.2762 ≤ score q (hex.weightLog false) 1 (3/4) := by
  simp [q,score,weightLog]
  beal_num

private theorem raw5a : 0.5986 ≤ score q (hex.weightLog true) 1 (4/5) := by
  simp [q,score,weightLog]
  beal_num

private theorem raw5b : 0.2878 ≤ score q (hex.weightLog false) 1 (4/5) := by
  simp [q,score,weightLog]
  beal_num

theorem active (s : Bool) (hp : δ p = 0) (h : 3 ≤ ν p W)
    (j : JExact (r-1) (ν p W) (ν p W-1)) :
    hex.Local p q (orient s r) (weight s p W * ν p W - γ p/2) := by
  rw [weight_eq s hp]
  rcases rem_cases h with z|⟨a,b⟩|⟨a,b⟩
  · rw [z,mul_zero,add_zero]
    cases s
    · exact (Price.long h).flag j
    · exact (Price.short h).flag j
  · have u := orient_flag j.bound s
    cases s
    · apply Local.scaled false (ν p W-γ p) (3/4) 0.2762 u _ _
        (by norm_num) (by norm_num) _ _ raw4
      all_goals by_cases h3 : p.val = 3 <;> norm_num [vd,vf,depth,wild,n,γ,h3,rate] <;> linarith
    · exact ((Price.high a).flag j).mono (by norm_num [rate]; linarith)
  · have u := orient_flag j.bound s
    cases s
    · apply Local.scaled false (ν p W-γ p) (4/5) 0.2878 u _ _
        (by norm_num) (by norm_num) _ _ raw5b
      all_goals by_cases h3 : p.val = 3 <;> norm_num [vd,vf,depth,wild,n,γ,h3,rate] <;> linarith
    · apply Local.scaled true (ν p W-2*γ p) (4/5) 0.5986 u _ _
        (by norm_num) (by norm_num) _ _ raw5a
      all_goals by_cases h3 : p.val = 3 <;> norm_num [vd,vf,depth,wild,n,γ,h3,rate] <;> linarith

theorem dyadic (s : Bool) (hp : p.val = 2) (hm : 7/4 ≤ m)
    (h : (m ≤ 2 ∧ JExact r 0 (m-2)) ∨ (2 < m ∧ JExact (r-1) m (m-2))) :
    hex.Local p q (orient s r) (rate s*(m-1)-fee s) := by
  have b : Price s 3 (rate s) := by
    cases s
    · exact Price.long le_rfl
    · exact Price.short le_rfl
  rcases h with ⟨le,k⟩|⟨l,k⟩
  · exact b.two_light hp hm le k
  · exact b.two_flag hp l k

end OrderBound
