/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Harmonic.Packet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The same Bézout identity controls every complex embedding in the two charts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Real
open LocalJet.Mode (cubic)
open Campana (Primitive)
variable {X Y Z : ℤ} {w t c b : ℂ} {M : ℕ}

private theorem small (a : Point X Y Z w t c) (g : ‖c*b^10‖=1)
    (hx : X.natAbs ≤ M) (hz : Z.natAbs ≤ M) (ht : ‖t‖ ≤ 1) :
    ‖b‖^10 ≤ (M:ℝ) := by
  have hw : ‖w‖ ≤ 2 := by
    have r := congrArg (fun z : ℂ => ‖z‖) a.root
    change ‖w^2‖=‖(-2:ℂ)‖ at r
    rw [norm_pow,norm_neg] at r
    norm_num at r
    nlinarith
  have h := bezout a.root t
  rw [a.first,a.last] at h
  have e : (evalRow w t left*X+evalRow w t right*Z)*(c*b^10) = (denom:ℂ)*b^10 := by
    rw [← h]
    ring
  have size : (mass left:ℝ)+mass right ≤ denom := by exact_mod_cast total
  have pos : (0:ℝ) < denom := by exact_mod_cast (show 0<denom by decide +kernel)
  apply le_of_mul_le_mul_left _ pos
  calc
    _ = ‖(denom:ℂ)*b^10‖ := by rw [norm_mul,norm_pow,Complex.norm_natCast]
    _ ≤ ‖evalRow w t left*(X:ℂ)‖+‖evalRow w t right*(Z:ℂ)‖ := by
      rw [← e,norm_mul,g,mul_one]; exact norm_add_le ..
    _ ≤ ((mass left:ℝ)+mass right)*M := by
      rw [norm_mul,norm_mul,norm_int,norm_int,add_mul]
      exact add_le_add
        (mul_le_mul (row_bound left hw ht) (by exact_mod_cast hx) (by positivity) (by positivity))
        (mul_le_mul (row_bound right hw ht) (by exact_mod_cast hz) (by positivity) (by positivity))
    _ ≤ _ := mul_le_mul_of_nonneg_right size (by positivity)

private theorem largest (s : Data X Y Z) (a : Point X Y Z w t c) (g : c*b^10=1)
    (hx : X.natAbs ≤ M) (hy : Y.natAbs ≤ M) (hz : Z.natAbs ≤ M) :
    (max ‖t*b‖ ‖b‖)^10 ≤ (M:ℝ) := by
  rcases le_total ‖t‖ 1 with sm|lg
  · rw [max_eq_right (by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) sm)]
    exact small a (by rw [g,norm_one]) hx hz sm
  have u := (a.factors s).1
  rw [max_eq_left (by rw [norm_mul]; exact le_mul_of_one_le_left (norm_nonneg _) lg)]
  exact small (a.reciprocal s u) (by rw [scale_inv g u,norm_neg,norm_one]) hy hz
    (by rw [norm_inv]; exact inv_le_one_of_one_le₀ lg)

private theorem sum_bound (both : Bool) (t b : ℂ) :
    ‖num both t*b‖^((2:ℝ)/3)+‖den both t*b‖^((2:ℝ)/3) ≤
      2*(2*max ‖t*b‖ ‖b‖)^((2:ℝ)/3) := by
  have u : ‖t*b‖+‖b‖ ≤ 2*max ‖t*b‖ ‖b‖ := by
    rw [two_mul]; exact add_le_add (le_max_left ..) (le_max_right ..)
  rw [two_mul]
  apply add_le_add
  · apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    apply le_trans _ u
    cases both
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · rw [num,ite_eq_left rfl,sub_mul,one_mul]; exact norm_sub_le ..
  · apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    apply le_trans _ u
    cases both
    · rw [den,ite_eq_right (by decide : ¬ false=true),one_mul]
      exact le_add_of_nonneg_left (norm_nonneg _)
    · rw [den,ite_eq_left rfl,add_mul,one_mul]; exact norm_add_le ..

theorem arch {w t c b : Qbar} (both : Bool) (s : Data X Y Z)
    (a : Point X Y Z w t c) (g : c*b^10=1)
    (hx : X.natAbs ≤ M) (hy : Y.natAbs ≤ M) (hz : Z.natAbs ≤ M)
    (σ : Qbar →+* ℂ) :
    log (‖σ (num both t*b)‖^((2:ℝ)/hex.n)+‖σ (den both t*b)‖^((2:ℝ)/hex.n)) ≤
      2*log 2 + log M/15 := by
  have e : σ c * σ b^10=1 := by rw [← map_pow,← map_mul,g,map_one]
  have v := norm_pos_iff.mpr (scale_ne e)
  have m : 0 < max ‖σ t*σ b‖ ‖σ b‖ := lt_max_of_lt_right v
  have h := log_le_log (by positivity) (largest s (a.map σ) e hx hy hz)
  rw [log_pow,Nat.cast_ofNat] at h
  have u := (a.map σ).factors s
  have d : den both (σ t)≠0 := by cases both <;> first | exact one_ne_zero | exact u.2.2.1
  have q := norm_pos_iff.mpr (mul_ne_zero d (scale_ne e))
  rw [map_mul,map_mul,num_map,den_map,show (2:ℝ)/hex.n=2/3 by norm_num [Shape.n]]
  apply le_trans (log_le_log (by positivity) (sum_bound both (σ t) (σ b)))
  rw [log_mul (by norm_num) (by positivity),log_rpow (by positivity),log_mul (by norm_num) m.ne']
  linarith [log_two_gt_d9]

end Harmonic
