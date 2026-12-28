/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Only powers of 2, 3, 5 or 7 remain when the minimum order reaches 145. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Limits
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {X Y Z : ℤ} {n p : ℕ}

private theorem single (hp : p.Prime) (hn : n ≠ 0)
    (all : ∀ q : ℕ, q.Prime → q ∣ n → q=p) : n = p^(n.factorization p) := by
  obtain ⟨k,e⟩ := (hp.pow_dvd_iff_le_factorization hn).mpr (le_refl (n.factorization p))
  have one : k=1 := by
    by_contra v
    obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd v
    have le : q ∣ n := by rw [e]; exact dvd_mul_of_dvd_right dq _
    have dp : p ∣ k := (all q hq le) ▸ dq
    have div : p^(n.factorization p + 1) ∣ n := by
      rw [pow_succ]
      exact dvd_trans (mul_dvd_mul_left _ dp) (dvd_of_eq e.symm)
    have bad := (hp.pow_dvd_iff_le_factorization hn).mp div
    omega
  rw [one,mul_one] at e
  exact e

private theorem alone (hi : n < 2^475) (mixed : 2 ∣ n → 3 ∣ n → n < 2^370)
    (f : IsKFull 145 n) (pos : 0 < n) {p q : ℕ} (a : p.Prime) (b : q.Prime)
    (u : p ∣ n) (v : q ∣ n) (lt : p < q) : False := by
  have cop := (Nat.coprime_primes a b).mpr lt.ne
  have z := Nat.le_of_dvd pos (((cop.pow_left 145).pow_right 145).mul_dvd_of_dvd_of_dvd
    (f p a u) (f q b v))
  rw [← mul_pow] at z
  have l : p*q < 10 := by
    by_contra! h
    exact hi.not_ge ((show 2^475 ≤ 10^145 by decide +kernel).trans
      ((Nat.pow_le_pow_left h 145).trans z))
  have g : q < 5 := by
    by_contra! h
    exact l.not_ge (show 2*5 ≤ p*q from Nat.mul_le_mul a.two_le h)
  have f4 : q ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) b
  have p2 := a.two_le
  have hp : p = 2 := by omega
  have hq : q = 3 := by omega
  subst p q
  exact (mixed u v).not_ge ((show 2^370 ≤ (2*3)^145 by decide +kernel).trans z)

def Candidates (n : ℕ) : Prop :=
  (∃ e, 145 ≤ e ∧ e < 390 ∧ n = 2^e) ∨ (∃ e, 145 ≤ e ∧ e < 300 ∧ n = 3^e) ∨
  (∃ e, 145 ≤ e ∧ e < 205 ∧ n = 5^e) ∨ (∃ e, 145 ≤ e ∧ e < 170 ∧ n = 7^e)

set_option exponentiation.threshold 550 in
private theorem sparse (hi : n < 2^475) (even : 2 ∣ n → n < 2^390)
    (mixed : 2 ∣ n → 3 ∣ n → n < 2^370)
    (f : IsKFull 145 n) (big : 1 < n) : Candidates n := by
  have pos : 0 < n := by omega
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd big.ne'
  have all (q : ℕ) (hq : q.Prime) (v : q ∣ n) : q=p := by
    rcases lt_trichotomy q p with l|l|l
    · exact (alone hi mixed f pos hq hp v d l).elim
    · exact l
    exact (alone hi mixed f pos hp hq d v l).elim
  have e := single hp pos.ne' all
  have t := (hp.pow_dvd_iff_le_factorization pos.ne').mp (f p hp d)
  have h : p < 11 := by
    by_contra! h
    exact hi.not_ge ((show 2^475 ≤ 11^145 by decide +kernel).trans
      ((Nat.pow_le_pow_left h 145).trans (Nat.le_of_dvd pos (f p hp d))))
  have tabs : ∀ i : Fin 11, i.val.Prime → i.val=2 ∨ i.val=3 ∨ i.val=5 ∨ i.val=7 := by
    decide +kernel
  rcases tabs ⟨p,h⟩ hp with p2|p3|p5|p7
  · change p = 2 at p2
    subst p
    exact .inl ⟨_,t,(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (e.symm.trans_lt (even d)),e⟩
  · change p = 3 at p3
    subst p
    exact .inr (.inl ⟨_,t,(Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp
      (e.symm.trans_lt (hi.trans_le (by decide +kernel : 2^475 ≤ 3^300))),e⟩)
  · change p = 5 at p5
    subst p
    exact .inr (.inr (.inl ⟨_,t,(Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp
      (e.symm.trans_lt (hi.trans_le (by decide +kernel : 2^475 ≤ 5^205))),e⟩))
  · change p = 7 at p7
    subst p
    exact .inr (.inr (.inr ⟨_,t,(Nat.pow_lt_pow_iff_right (by decide : 1 < 7)).mp
      (e.symm.trans_lt (hi.trans_le (by decide +kernel : 2^475 ≤ 7^170))),e⟩))

theorem alternatives (s : Data X Y Z) (fx : IsKFull 3 X.natAbs) (fy : IsKFull 2 Y.natAbs)
    (fz : IsKFull 145 Z.natAbs) (big : 1 < Z.natAbs) : Candidates Z.natAbs :=
  have o := deep_of_full s fx fy fz
  sparse (upper s o) (even_upper s o) (mixed_upper s o) fz big

set_option exponentiation.threshold 550 in
theorem not_high (s : Data X Y Z) (fx : IsKFull 3 X.natAbs) (fy : IsKFull 2 Y.natAbs)
    (big : 1 < Z.natAbs) : ¬ IsKFull 390 Z.natAbs := by
  intro fz
  have o := deep_of_full s fx fy (fz.mono (by decide : 145 ≤ 390))
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd big.ne'
  have le := Nat.le_of_dvd (Int.natAbs_pos.mpr s.hz) (fz p hp d)
  by_cases h : p=2
  · subst p
    exact (even_upper s o d).not_ge le
  have k : 3 ≤ p := by have := hp.two_le; omega
  exact (upper s o).not_ge ((show 2^475 ≤ 3^390 by decide +kernel).trans
    ((Nat.pow_le_pow_left k 390).trans le))

/-- The nonunit signed sum has a prime to order between 1 and 389. -/
theorem moderate (s : Data X Y Z) (fx : IsKFull 3 X.natAbs) (fy : IsKFull 2 Y.natAbs)
    (big : 1 < Z.natAbs) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Z.natAbs ∧ ¬ p^390 ∣ Z.natAbs := by
  by_contra! h
  exact not_high s fx fy big h

end Limits
