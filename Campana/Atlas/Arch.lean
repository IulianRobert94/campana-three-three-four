/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Norm
public import Campana.Atlas.Packet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! At every embedding one chart has bounded argument, so the Bézout weights give a global height bound. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Real

variable {X Y Z : ℤ} {s : Spec} {m : Chart} {r : Cover} {w t c b : ℂ}

private theorem small (a : Point s m X Y Z w t c) (g : c*b^(2*s.n)=1)
    (bound : Z.natAbs ≤ X.natAbs) (ht : ‖t‖ ≤ 1) :
    (s.D:ℝ)*‖b‖^(2*s.n) ≤ (2:ℝ)^s.weight*X.natAbs := by
  have hw := a.shape.radius a.root
  have z : ‖t^2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ht
  have h := a.ok.restore a.root (t^2)
  rw [a.first,a.last] at h
  have d := congrArg (fun x : ℂ => x*b^(2*s.n)) h
  have e : m.U.value w (t^2)*(X:ℂ)+m.V.value w (t^2)*(-(Z:ℂ)) =
      (s.D:ℂ)*b^(2*s.n) := by
    change (_+_)*_=_ at d
    rw [← d]
    linear_combination -(m.U.value w (t^2)*X + m.V.value w (t^2)*(-Z:ℂ))*g
  have size : (m.U.weight 64:ℝ)+m.V.weight 64 ≤ 2^s.weight := by exact_mod_cast a.ok.mass
  calc
    _ = ‖(s.D:ℂ)*b^(2*s.n)‖ := by rw [norm_mul,norm_pow,Complex.norm_natCast]
    _ ≤ ‖m.U.value w (t^2)*(X:ℂ)‖+‖m.V.value w (t^2)*(-(Z:ℂ))‖ := by
      rw [← e]; exact norm_add_le ..
    _ ≤ ((m.U.weight 64:ℝ)+m.V.weight 64)*X.natAbs := by
      rw [norm_mul,norm_mul,norm_neg,norm_int,norm_int,add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (m.U.estimate hw z) (by positivity))
        (mul_le_mul (m.V.estimate hw z) (by exact_mod_cast bound) (by positivity) (by positivity))
    _ ≤ _ := mul_le_mul_of_nonneg_right size (by positivity)

open LocalJet (Mode)

def archCost (A : Mode) (s : Spec) (X : ℤ) :=
  log 2 + A.scale*(s.weight*log 2 + log X.natAbs-log s.D)/s.deg

private theorem close_bound (A : Mode) (a : Point s m X Y Z w t c) (g : c*b^(2*s.n)=1)
    (bound : Z.natAbs ≤ X.natAbs) (ht : ‖t‖ ≤ 1) :
    log (‖t*b‖^A.scale+‖b‖^A.scale) ≤ archCost A s X := by
  have v := norm_pos_iff.mpr (scale_ne a.shape g)
  have size := small a g bound ht
  have dp : (0:ℝ) < s.D := by exact_mod_cast a.shape.den.1
  have x : (0:ℝ) < X.natAbs := by
    by_contra! h
    linarith [show 0 < (s.D:ℝ)*‖b‖^(2*s.n) by positivity,
      mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 2^s.weight by positivity) h]
  have mag := log_le_log (by positivity) size
  rw [log_mul dp.ne' (by positivity),log_pow,log_mul (by positivity) x.ne',log_pow] at mag
  have r : ‖t*b‖^A.scale+‖b‖^A.scale ≤ 2*‖b‖^A.scale := by
    rw [two_mul,norm_mul]
    exact add_le_add_left (Real.rpow_le_rpow (by positivity)
      (mul_le_of_le_one_left v.le ht) A.pos.le) _
  apply le_trans (log_le_log (by positivity) r)
  rw [log_mul (by positivity) (by positivity),log_rpow v,archCost]
  apply add_le_add_right
  rw [le_div_iff₀ a.shape.deg_pos,Spec.deg]
  linarith only [mul_le_mul_of_nonneg_left mag A.pos.le]

theorem arch {w t c b : Qbar} (A : Mode) (hr : Good r) (s0 : Data X Y Z)
    (f : Point r.s r.front X Y Z w t c) (g : c*b^(2*r.s.n)=1) (bound : Z.natAbs ≤ X.natAbs)
    (σ : Qbar →+* ℂ) :
    log (‖σ (t*b)‖^((2:ℝ)/A.geo.n)+‖σ b‖^((2:ℝ)/A.geo.n)) ≤ archCost A r.s X := by
  have a := f.map σ
  have z : σ c*(σ b)^(2*r.s.n)=1 := by rw [← map_pow,← map_mul,g,map_one]
  have u := (map_ne_zero σ).mpr (f.factors s0).1
  rw [map_mul]
  rcases le_total ‖σ t‖ 1 with sm|lg
  · exact close_bound A a z bound sm
  have d0 : ‖(σ t)⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ lg
  have y := close_bound A (Point.reciprocal hr u a) (flip_scale z u) bound d0
  rw [inv_mul_cancel_left₀ u,add_comm] at y
  exact y

end Atlas
