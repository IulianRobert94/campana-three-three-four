/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Cutoffs
public import Campana.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The nonunit sum or difference of two coprime perfect powers, excluding the pair of squares. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Campana
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {X Y Z : ℤ} {x y a b : ℕ}

theorem perfect (x a : ℕ) : IsKFull a (x^a) :=
  fun _ hp d => pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow d) a

private theorem triple (h : X.natAbs=x^3) : ∃ t : ℤ, X=t^3 := by
  rcases Int.natAbs_eq_iff.mp h with e|e
  · exact ⟨x,by simpa only [Nat.cast_pow] using e⟩
  · refine ⟨-(x:ℤ),?_⟩
    rw [e,Nat.cast_pow]
    ring

private theorem signed_data (hx : X ≠ 0) (hy : Y ≠ 0) (hz : Z ≠ 0)
    (e : X+Y=Z) (h : IsCoprime X Y) : Data X Y Z := by
  apply primitive_of_coprime hx hy hz e
  apply Int.isCoprime_iff_nat_coprime.mp
  rw [← e,add_comm]
  simpa only [mul_one] using h.add_mul_left_right 1

private theorem pair23 (s : Data X Y Z) (h : IsCoprime X Y)
    (cx : X.natAbs=x^3) (cy : Y.natAbs=y^2)
    (large : 1 < Z.natAbs) (fz : IsKFull 145 Z.natAbs) : False := by
  obtain ⟨t,rfl⟩ := triple cx
  rcases Int.natAbs_eq_iff.mp cy with e|e
  · rw [Nat.cast_pow] at e
    subst Y
    have q : t^3= -((-t)^3) := by ring
    rw [q] at s h
    exact Mordell.no_square_cube s h fz large
  · rw [Nat.cast_pow] at e
    subst Y
    have nh : IsCoprime (-(t^3)) ((y:ℤ)^2) := by simpa only [neg_neg] using h.neg_left.neg_right
    have nhy : (y:ℤ)^2 ≠ 0 := neg_ne_zero.mp s.hy
    have v := signed_data (neg_ne_zero.mpr s.hx) nhy (neg_ne_zero.mpr s.hz)
      (by linarith [s.sum]) nh
    exact Mordell.no_square_cube v nh (by rwa [Int.natAbs_neg]) (by rwa [Int.natAbs_neg])

private theorem pair42 (s : Data X Y Z) (h : IsCoprime X Y)
    (cx : X.natAbs=x^4) (cy : Y.natAbs=y^2)
    (large : 1 < Z.natAbs) (fz : IsKFull 145 Z.natAbs) : False := by
  have fx : IsKFull 4 X.natAbs := by rw [cx]; exact perfect x 4
  have fy : IsKFull 2 Y.natAbs := by rw [cy]; exact perfect y 2
  have even := (Quarter.obstruction s fx fy fz large).1
  rcases Limits.alternatives s (fx.mono (by decide)) fy fz large with
    ⟨k,lo,_,e⟩|⟨k,_,_,e⟩|⟨k,_,_,e⟩|⟨k,_,_,e⟩
  · exact dyadic_signed s h cx cy (by omega) e
  · rw [e] at even
    exact (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow even)
  · rw [e] at even
    exact (by decide : ¬2 ∣ 5) (Nat.prime_two.dvd_of_dvd_pow even)
  · rw [e] at even
    exact (by decide : ¬2 ∣ 7) (Nat.prime_two.dvd_of_dvd_pow even)

private theorem pair (s : Data X Y Z) (h : IsCoprime X Y)
    (ea : 3 ≤ a) (eb : 2 ≤ b) (cx : X.natAbs=x^a) (cy : Y.natAbs=y^b)
    (large : 1 < Z.natAbs) (fz : IsKFull 145 Z.natAbs) : False := by
  have fx : IsKFull a X.natAbs := by rw [cx]; exact perfect _ _
  have fy : IsKFull b Y.natAbs := by rw [cy]; exact perfect _ _
  by_cases hb : 3 ≤ b
  · exact OrderBound.signed le_rfl s.sum.symm large s.hx s.hy
      (Int.isCoprime_iff_nat_coprime.mp h) (fx.mono ea) (fy.mono hb) fz
  obtain rfl : b=2 := by omega
  by_cases high : 5 ≤ a
  · exact (Quarter.obstruction s (fx.mono (by omega)) fy fz large).2 (fx.mono high)
  rcases (by omega : a=3 ∨ a=4) with rfl|rfl
  · exact pair23 s h cx cy large fz
  · exact pair42 s h cx cy large fz

/-- Signed and uniform. A nonunit gap between perfect powers has a nonzero
prime order at most 144, unless both written exponents are two. -/
theorem power_gap (ha : 2 ≤ a) (hb : 2 ≤ b) (hi : 3 ≤ a ∨ 3 ≤ b)
    (hx : X ≠ 0) (hy : Y ≠ 0) (hz : Z ≠ 0) (sum : X+Y=Z)
    (cop : X.natAbs.Coprime Y.natAbs)
    (cx : X.natAbs=x^a) (cy : Y.natAbs=y^b) (large : 1 < Z.natAbs) :
    ¬ IsKFull 145 Z.natAbs := by
  intro fz
  have h := Int.isCoprime_iff_nat_coprime.mpr cop
  have s := signed_data hx hy hz sum h
  have t := signed_data hy hx hz ((add_comm Y X).trans sum) h.symm
  rcases hi with e|e
  · exact pair s h e hb cx cy large fz
  · exact pair t h.symm e ha cy cx large fz

end Campana
