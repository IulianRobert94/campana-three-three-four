/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Mordell.Cross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Combine the real and two-adic sizes of the same integer determinant. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Mordell
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

abbrev Short (h l : ℕ) (A B : ℤ) : Prop :=
  Compatible h A B ∧ (|A|+3*B)*2^l < 2^h

abbrev Near (h l L K : ℕ) (A B : ℤ) : Prop :=
  Compatible h A B ∧ |G A B| * 2^L < 2^h*B^2 ∧ B*2^K < 2*2^h*(2^l)^2

variable {z v A B C D : ℤ} {h k l L K : ℕ}

theorem slope_min (A B z v : ℤ) : 3*B^2*v^2 ≤ slope A B z v := by
  unfold slope
  nlinarith only [sq_nonneg (A*v+B*z),sq_nonneg (A*v),sq_nonneg (B*z)]

namespace Trapped
variable (t : Trapped k z v)
include t

theorem short_cross (p : Short h l A B) (lo : h ≤ k) (s : |v| ≤ 2^l) :
    A*v-B*z = 0 := by
  apply Int.eq_zero_of_abs_lt_dvd (t.divisible p.1 lo)
  have bp := p.1.1
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul,abs_mul,abs_of_pos bp]
  have i := mul_le_mul_of_nonneg_left t.close bp.le
  have j := mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ |A|+3*B)
  linarith only [i,j,p.2]

theorem near_cross (p : Near h l L K A B) (lo : h ≤ k) (hi : k ≤ K) (s : 2^l ≤ |v|) (limit : |v| ≤ 2^L) :
    A*v-B*z = 0 := by
  apply Int.eq_zero_of_abs_lt_dvd (t.divisible p.1 lo)
  have bp := p.1.1
  have vp := sq_pos_of_ne_zero t.nz
  have fa : |G A B| * |v|^3 < 2^h*B^2*v^2 := by
    have d := (mul_le_mul_of_nonneg_left limit (abs_nonneg _)).trans_lt p.2.1
    have r := mul_lt_mul_of_pos_right d vp
    rwa [show |G A B| * |v|^3 = |G A B| * |v| * v^2 by rw [pow_succ',sq_abs];ring]
  have fb : (2:ℤ)^k*B^3 < 2*2^h*B^2*v^2 := by
    have d := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hi) bp.le
    have r : ((2:ℤ)^l)^2 ≤ v^2 := by rw [← sq_abs v]; exact pow_le_pow_left₀ (by positivity) s _
    have w := mul_le_mul_of_nonneg_left r (by positivity : (0:ℤ) ≤ 2*2^h)
    have j := mul_lt_mul_of_pos_right (d.trans_lt (p.2.2.trans_le w)) (by positivity : 0 < B^2)
    linarith only [j]
  have minv := slope_min A B z v
  have sn : 0 ≤ slope A B z v := (by positivity : 0 ≤ 3*B^2*v^2).trans minv
  have w := abs_sub (G A B*v^3) (G z v*B^3)
  rw [difference,abs_mul,abs_of_nonneg sn,abs_mul,abs_pow,abs_mul,t.eq,abs_neg,
    abs_of_pos (by positivity : (0:ℤ) < 2^k),abs_pow B,abs_of_pos bp] at w
  have d := mul_le_mul_of_nonneg_left minv (abs_nonneg (A*v-B*z))
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 3*B^2*v^2)
  linarith only [d,w,fa,fb]

theorem small (lo : h ≤ k) (s : |v| ≤ 2^l)
    (a : Short h l A B) (b : Short h l C D) (dc : A*D ≠ B*C) : False :=
  t.incompatible dc (t.short_cross a lo s) (t.short_cross b lo s)

theorem sector (lo : h ≤ k) (hi : k ≤ K) (s : 2^l ≤ |v|) (limit : |v| ≤ 2^L)
    (c : Near h l L K A B) (d : Near h l L K C D) (df : A*D ≠ B*C) : False :=
  t.incompatible df (t.near_cross c lo hi s limit) (t.near_cross d lo hi s limit)

end Trapped

end Mordell
