/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Mordell.Planes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Two small boxes suffice at five. The exponent is read only modulo six. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Mordell
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {k L I J : ℕ} {f : Form} {m u v r a b c d : ℤ}

private theorem period (k : ℕ) : (5:ℤ)^k ≡ 5^(k%6) [ZMOD 15624] := by
  have t := (show (5:ℤ)^6 ≡ 1 [ZMOD 15624] by decide +kernel).pow (k/6)
  rw [one_pow,← pow_mul] at t
  have g := t.mul_left ((5:ℤ)^(k%6))
  rwa [← pow_add,Nat.mod_add_div,mul_one] at g

private theorem index {i : ℤ} {n : ℕ} (h : |i| < (n:ℤ)+1) :
    ∃ j : Fin (2*n+1), (j.val:ℤ)-n=i := by
  have a := abs_lt.mp h
  exact ⟨⟨(i+n).toNat,by omega⟩,by simp; omega⟩

abbrev Box (L : ℕ) (r a b c d : ℤ) (I J : ℕ) : Prop :=
  (5:ℤ)^72 ∣ a-r*b ∧ (5:ℤ)^72 ∣ c-r*d ∧ a*d-b*c=5^72 ∧
  (|c|+|d|)*2^L < 5^72*((I:ℤ)+1) ∧ (|a|+|b|)*2^L < 5^72*((J:ℤ)+1)

abbrev Reject (f : Form) (m a b c d : ℤ) (I J : ℕ) : Prop :=
  ∀ i : Fin (2*I+1), ∀ j : Fin (2*J+1), ∀ k : Fin 6,
    let x := (i.val:ℤ)-I
    let y := (j.val:ℤ)-J
    f.value (x*a+y*c) (x*b+y*d) % 15624 ≠ m*5^k.val % 15624

theorem Cut.box (w : Cut 5 k L f m u v) (h : (5:ℤ)^72 ∣ u-r*v)
    (t : Box L r a b c d I J) (no : Reject f m a b c d I J) : False := by
  obtain ⟨i,hi⟩ := Cut.cross h t.2.1
  obtain ⟨j,hj⟩ := dvd_neg.mpr (Cut.cross h t.1)
  simp only [Nat.cast_ofNat] at hi hj
  have dn := t.2.2.1
  have pos : 0 < (5:ℤ)^72 := by positivity
  have hi' : |i| < (I:ℤ)+1 := by
    apply lt_of_mul_lt_mul_left _ pos.le
    rw [← abs_of_pos pos,← abs_mul,← hi,abs_of_pos pos]
    exact (w.bound c d).trans_lt t.2.2.2.1
  have hj' : |j| < (J:ℤ)+1 := by
    apply lt_of_mul_lt_mul_left _ pos.le
    rw [← abs_of_pos pos,← abs_mul,← hj,abs_neg,abs_of_pos pos]
    exact (w.bound a b).trans_lt t.2.2.2.2
  have ux : i*a+j*c=u := by
    apply mul_left_cancel₀ pos.ne'
    linear_combination u*dn-a*hi-c*hj
  have vy : i*b+j*d=v := by
    apply mul_left_cancel₀ pos.ne'
    linear_combination v*dn-b*hi-d*hj
  obtain ⟨x,hx⟩ := index hi'
  obtain ⟨y,hy⟩ := index hj'
  specialize no x y ⟨k%6,Nat.mod_lt _ (by decide)⟩
  dsimp only at no
  rw [hx,hy,ux,vy,w.eq] at no
  exact no ((period k).mul_left m).eq

end Mordell
