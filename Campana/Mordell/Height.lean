/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Mordell.Cubes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! In the sparse range the cubefull and squareful terms nearly cancel. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Mordell
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Real
variable {X Y Z : ℤ}

private theorem upper (s : Data X Y Z) (o : Limits.Deep X Y Z)
    (hz : 145*log 2 ≤ log Z.natAbs) : X.natAbs < 2^510 := by
  have x : (0:ℝ) < X.natAbs := by exact_mod_cast Int.natAbs_pos.mpr s.hx
  have z : (0:ℝ) < Z.natAbs := by exact_mod_cast Int.natAbs_pos.mpr s.hz
  apply log_to_int (Int.natAbs_pos.mpr s.hx)
  rw [Nat.cast_ofNat]
  have cmp : 0 < (X.natAbs:ℝ)/Z.natAbs := by positivity
  rcases le_total (((2:ℝ)^12)^2) ((X.natAbs:ℝ)/Z.natAbs) with big|small
  · have good (p : Nat.Primes) : cost X Y Z p ≤ 0 := by
      have e := cost_ratio o.toOrders (le_refl (0:ℝ))
        (fun p => (o.high p).imp_right (by intro hp; linarith)) p
      simpa only [zero_mul] using e
    have u := Limits.large_height s (by linarith only [hz,log_two_gt_d9])
      HasPrimeSum.zero (fun p => Or.inl (good p)) (Real.le_sqrt_of_sq_le big)
      (Real.sq_sqrt cmp.le).ge
    rw [log_sqrt cmp.le,log_div x.ne' z.ne'] at u
    linarith only [u,log_two_gt_d9]
  have zlt := log_lt_log z (show (Z.natAbs:ℝ) < 2^475 by exact_mod_cast Limits.upper s o)
  have st := log_le_log cmp small
  rw [log_pow,Nat.cast_ofNat] at zlt
  rw [log_div x.ne' z.ne',log_pow,log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at st
  linarith only [st,zlt,log_two_gt_d9]

private theorem upper_two (s : Data X Y Z) (o : Limits.Deep X Y Z)
    (even : 2 ∣ Z.natAbs) (hz : 145*log 2 ≤ log Z.natAbs) : X.natAbs < 2^416 := by
  have x : (0:ℝ) < X.natAbs := by exact_mod_cast Int.natAbs_pos.mpr s.hx
  have z : (0:ℝ) < Z.natAbs := by exact_mod_cast Int.natAbs_pos.mpr s.hz
  apply log_to_int (Int.natAbs_pos.mpr s.hx)
  rw [Nat.cast_ofNat]
  have cmp : 0 < (X.natAbs:ℝ)/Z.natAbs := by positivity
  rcases le_total (((2:ℝ)^12)^2) ((X.natAbs:ℝ)/Z.natAbs) with big|small
  · have hs : HasPrimeSum (fun p => -1.56*δ p) (-1.56*log 2) := HasPrimeSum.two.const_mul _
    have ok (p : Nat.Primes) : cost X Y Z p ≤ -1.56*δ p ∨
        145 ≤ ν p Z ∧ -1.56*δ p-0.517*γ p ≤ -1.56*δ p := by
      by_cases v : p.val = 2
      · have lo : 1 ≤ ν p Z := by
          have l := (Nat.prime_two.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr s.hz)).mp even
          rw [ν,v]
          exact_mod_cast l
        exact .inr ⟨(o.high p).resolve_left (by linarith),by linarith [(marks p).2.1]⟩
      have j := cost_ratio o.toOrders (le_refl (0:ℝ))
        (fun p => (o.high p).imp_right (by intro hp; linarith)) p
      exact .inl (by simpa only [δ,ite_eq_right v,mul_zero,zero_mul] using j)
    have u := Limits.large_height s hz hs ok (Real.le_sqrt_of_sq_le big)
      (Real.sq_sqrt cmp.le).ge
    rw [log_sqrt cmp.le,log_div x.ne' z.ne'] at u
    linarith only [u,log_two_gt_d9]
  have zlt := log_lt_log z (show (Z.natAbs:ℝ) < 2^390 by exact_mod_cast Limits.even_upper s o even)
  have st := log_le_log cmp small
  rw [log_pow,Nat.cast_ofNat] at zlt
  rw [log_div x.ne' z.ne',log_pow,log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at st
  linarith only [st,zlt,log_two_gt_d9]

theorem cancel (s : Data X Y Z) (o : Limits.Deep X Y Z)
    (lower : 2^145 ≤ Z.natAbs) (odd : ¬2 ∣ Z.natAbs → 2^210 ≤ Z.natAbs) :
    9*Z.natAbs < X.natAbs ∧ X.natAbs < 2^510 ∧ (2 ∣ Z.natAbs → X.natAbs < 2^416) := by
  have hz := log_le_log (by positivity : 0 < (2:ℝ)^145)
    (show (2:ℝ)^145 ≤ Z.natAbs by exact_mod_cast lower)
  rw [log_pow,Nat.cast_ofNat] at hz
  have z : (0:ℝ) < Z.natAbs := by exact_mod_cast Int.natAbs_pos.mpr s.hz
  refine ⟨?_,upper s o hz,fun e => upper_two s o e hz⟩
  have sep : 3^2 < (X.natAbs:ℝ)/Z.natAbs := by
    by_cases e : 2 ∣ Z.natAbs
    · exact Limits.near s o hz e
    have l := log_le_log (by positivity : 0 < (2:ℝ)^210)
      (show (2:ℝ)^210 ≤ Z.natAbs by exact_mod_cast odd e)
    rw [log_pow,Nat.cast_ofNat] at l
    exact lt_trans (by norm_num) (Limits.dominates s o l)
  have f := (lt_div_iff₀ z).mp sep
  rw [show (3:ℝ)^2=9 by norm_num] at f
  exact_mod_cast f

theorem cube_size {x y : ℤ} (e : -(y^3)+x^2=Z)
    (sep : 9*Z.natAbs < (-(y^3)).natAbs) (lim : (-(y^3)).natAbs < 2^510)
    (nz : Z ≠ 0) : 1 < y ∧ y < (2^85:ℤ)^2 ∧ 9*(Z.natAbs:ℤ)<y^3 := by
  rw [Int.natAbs_neg] at sep
  have yp : 1 < y^3 := by
    have h := Int.natAbs_pos.mpr nz
    have r : 0 ≤ x^2 := sq_nonneg x
    omega
  have le : 1 < y := by
    by_contra! h
    have f : 0 ≤ y^2+y+1 := by nlinarith [sq_nonneg (2*y+1)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) f,yp]
  rw [Int.natAbs_neg,Int.natAbs_pow] at lim
  have q : y.natAbs < (2^85)^2 :=
    (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp (lim.trans_le (by decide +kernel))
  exact ⟨le,by omega,by omega⟩

theorem even_size {y : ℤ} (lim : (-(y^3)).natAbs < 2^416) : y < (2^70:ℤ)^2 := by
  rw [Int.natAbs_neg,Int.natAbs_pow] at lim
  have q : y.natAbs < (2^70)^2 :=
    (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp (lim.trans_le (by decide +kernel))
  omega

end Mordell
