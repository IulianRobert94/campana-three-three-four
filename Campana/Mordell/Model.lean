/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Mordell.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Normalize signs of the two integer coefficients and certify their short list. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Mordell
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {x y T D u v a b c : ℤ}

structure Model (D y T b a c : ℤ) : Prop where
  range_a : 0 ≤ a ∧ a ≤ 42
  range_c : 0 ≤ c ∧ c ≤ 14
  range_b : (0 < D → -D < b ∧ b < 0) ∧ (D < 0 → 1 ≤ b ∧ b ≤ -D)
  norm : a^2-D*c^2=b^3
  line : ∃ u v : ℤ, u^2 ≤ y ∧ v^2 < y ∧ u^2-D*v^2=y*b ∧ c*P D u v+a*Q D u v=T*b^3

theorem model (h : Descent D x y T u v a b c) (d : 1 ≤ |D| ∧ |D| ≤ 7)
    (eq : x^2-D*T^2=y^3) (sep : 9*|D| * T^2 < y^3) :
    Model D y T b a.natAbs c.natAbs := by
  have cl := h.bound_c d eq sep
  have dl := abs_le.mp d.2
  have bl : b ≤ 7 := by
    rcases lt_or_ge D 0 with neg|pos
    · have := h.bound_neg neg
      omega
    · have := h.bound_pos (by rw [abs_of_nonneg pos] at d; omega)
      omega
  have f : a^2 ≤ 1715 := by
    have cp : c^2 ≤ 196 := by
      rw [← Int.natAbs_sq]
      have h' : (c.natAbs:ℤ) ≤ 14 := by omega
      nlinarith
    have s : b^3 ≤ 343 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr bl) (show 0 ≤ b^2+7*b+49 by nlinarith [sq_nonneg (2*b+7)])]
    nlinarith [h.norm,mul_le_mul_of_nonneg_right dl.2 (sq_nonneg c)]
  have ar : (a.natAbs:ℤ) ≤ 42 := by rw [← Int.natAbs_sq] at f; nlinarith
  refine ⟨⟨by omega,ar⟩,⟨by omega,by omega⟩,⟨h.bound_pos,h.bound_neg⟩,?_,?_⟩
  · rw [Int.natAbs_sq,Int.natAbs_sq,h.norm]
  have aux {w : ℤ} (z : ℤ) (e : w=z ∨ w= -z) : ∃ s : ℤ, s^2=1 ∧ w=z*s := by
    rcases e with q|q
    · exact ⟨1,by norm_num,by simpa using q⟩
    · exact ⟨-1,by norm_num,by simpa using q⟩
  obtain ⟨i,hi,ci⟩ := aux _ (Int.natAbs_eq c)
  obtain ⟨j,hj,aj⟩ := aux _ (Int.natAbs_eq a)
  have p : P D (i*u) (j*v) = i*P D u v := by
    unfold P
    linear_combination i*u^3*hi + 3*D*i*u*v^2*hj
  have q : Q D (i*u) (j*v) = j*Q D u v := by
    unfold Q
    linear_combination 3*j*v*u^2*hi + D*j*v^3*hj
  refine ⟨i*u,j*v,?_,?_,?_,?_⟩
  · rw [mul_pow,hi,one_mul]; exact h.hu
  · rw [mul_pow,hj,one_mul]; exact h.hv
  · rw [mul_pow,mul_pow,hi,hj,one_mul,one_mul,h.small]
  · rw [p,q,← mul_assoc,← mul_assoc,← ci,← aj,h.form]

namespace Model
variable (h : Model D y T b a c)
include h

theorem small_table {S : ℤ → ℤ → ℤ → Prop} (d : D < 0 ∨ 0 < D)
    (tab : ∀ i : Fin 43, ∀ j : Fin 15, ∀ k : Fin 15,
      let r : ℤ := (k.val:ℤ)-7
      ((0 < D → -D < r ∧ r < 0) ∧ (D < 0 → 1 ≤ r ∧ r ≤ -D)) →
      (i.val:ℤ)^2-D*(j.val:ℤ)^2=r^3 → S r i.val j.val)
    (bound : -7 ≤ D ∧ D ≤ 7) : S b a c := by
  have bb := h.range_b
  have bl : -7 ≤ b ∧ b ≤ 7 := by
    rcases d with d|d
    · have := bb.2 d; omega
    · have := bb.1 d; omega
  have al := h.range_a
  have cl := h.range_c
  specialize tab ⟨a.toNat,by omega⟩ ⟨c.toNat,by omega⟩ ⟨(b+7).toNat,by omega⟩
  dsimp only at tab
  rw [show (a.toNat:ℤ)=a by omega,show (c.toNat:ℤ)=c by omega,
    show ((b+7).toNat:ℤ)-7=b by omega] at tab
  exact tab bb h.norm

end Model

end Mordell
