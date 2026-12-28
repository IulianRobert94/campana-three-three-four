/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import OrderBound.Cubic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! An executable verifier for all odd coefficient pairs with product below 512. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace OrderBound
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

/-- The scan order is determined by the bound, not by the supplied list. -/
def scan (a b : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (512 ≤ a)
  | (u,v)::xs =>
    decide (good a b u v) &&
      if a*(b+2)<512 then scan a (b+2) xs else scan (a+2) 1 xs

theorem scan_sound {s t a b : ℕ} {l : List (ℕ × ℕ)}
    (ok : scan s t l = true)
    (ps : s%2 = 1) (pt : t%2 = 1)
    (pa : a%2 = 1) (pb : b%2 = 1) (small : a*b < 512)
    (next : s < a ∨ (s = a ∧ t ≤ b)) : ∃ u v, good a b u v := by
  induction l generalizing s t with
  | nil =>
    simp only [scan,decide_eq_true_eq] at ok
    have := Nat.mul_le_mul_left a (show 1 ≤ b by omega)
    rw [mul_one] at this
    omega
  | cons x l ih =>
    obtain ⟨u,v⟩ := x
    rw [scan,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases hit : s = a ∧ t = b
    · exact ⟨u,v,by rw [← hit.1,← hit.2]; exact ok.1⟩
    split at ok
    · exact ih ok.2 ps (by omega) (by omega)
    · apply ih ok.2 (by omega) (by decide)
      have ne : s ≠ a := by
        intro e
        have lo : t+2 ≤ b := by omega
        have k := Nat.mul_le_mul_left s lo
        rw [← e] at small
        omega
      omega

end OrderBound
