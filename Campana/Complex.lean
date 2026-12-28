/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Reserve
import all FixedGap.Arch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Controlling both root sizes from a ratio of only twelve bits. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Limits
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Real
variable {r x B u : ℂ} {M y : ℝ} {X Y Z : ℤ}

private theorem lower (h : 2^12 ≤ M) : 4 ≤ M^((1:ℝ)/6) := by
  have v := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 4^6)
    (show (4:ℝ)^6 ≤ M by linarith) (by norm_num : (0:ℝ) ≤ 1/6)
  rwa [← rpow_natCast_mul (by norm_num),show ((6:ℕ):ℝ)*(1/6) = 1 by norm_num,rpow_one] at v

private theorem scale (h : 2^12 ≤ M) (hy : 0 ≤ y) (u : y ≤ 8*M+16+53) :
    y^((1:ℝ)/6) ≤ 1.415*M^((1:ℝ)/6) := by
  have mp : 0 < M := by linarith
  have b := Real.rpow_le_rpow hy (show y ≤ 1.415^6*M by linarith)
    (by norm_num : (0:ℝ) ≤ 1/6)
  rwa [Real.mul_rpow (by norm_num) mp.le,← rpow_natCast_mul (by norm_num),
    show ((6:ℕ):ℝ)*(1/6) = 1 by norm_num,rpow_one] at b

private theorem root_small (h : Fiber B r) (hx : ‖B‖ ≤ 8*M+16) (hr : ‖r‖ ≤ 1) (hm : 2^12 ≤ M) :
    ‖r‖⁻¹^3 ≤ M := by
  have eq : (27:ℂ) = r^4+8*r^3+18*r^2-B*r^3 := by
    unfold Fiber at h
    linear_combination -h
  have bd : ‖(27:ℂ)‖ ≤ ‖r^4‖ + ‖(8:ℂ)*r^3‖ + ‖(18:ℂ)*r^2‖ + ‖B*r^3‖ := by
    conv_lhs => rw [eq]
    exact (norm_sub_le ..).trans (add_le_add_left
      ((norm_add_le ..).trans (add_le_add_left (norm_add_le ..) _)) _)
  simp only [norm_mul,norm_pow] at bd
  norm_num at bd hx
  have a : ‖r‖^4 ≤ 1 := pow_le_one₀ (norm_nonneg _) hr
  have pos := norm_pos_iff.mpr h.nonzero
  rw [inv_pow,inv_le_iff_one_le_mul₀ (by positivity)]
  have c : 0 ≤ (1-‖r‖)^2*(1+2*‖r‖) := by positivity
  have t := mul_le_mul_of_nonneg_right (show (6:ℝ) ≤ M by linarith)
    (by positivity : 0 ≤ ‖r‖^3)
  linarith only [a,c,bd,t,
    mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ ‖r‖^3)]

private theorem coefficient (h : Lift X Y Z u) (big : 2^12 ≤ M)
    (hx : (X.natAbs:ℝ)/Z.natAbs ≤ M^2) : ‖coeff u‖ ≤ 8*M+16 := by
  have eq : u^2 = 1 + (-(X:ℂ)/Z) := by linear_combination h.second
  have rb : ‖u‖^2 ≤ 1 + (X.natAbs:ℝ)/Z.natAbs := by
    rw [← norm_pow,eq]
    simpa [norm_div] using norm_add_le (1:ℂ) (-(X:ℂ)/Z)
  have size : ‖u‖ ≤ M+1 := by nlinarith
  unfold coeff
  rw [norm_mul,norm_pow]
  norm_num
  have v := norm_sub_le (1:ℂ) u
  rw [norm_one] at v
  linarith

private theorem archimedean (h : Fiber B r) (hx : ‖B‖ ≤ 8*M+16) (le : 2^12 ≤ M) (e : x^4 = r) :
    log (‖x‖^((2:ℝ)/Shape.hex.n)+‖x/r‖^((2:ℝ)/Shape.hex.n)) ≤
        log 1.43 + log M/6 := by
  have nr := h.nonzero
  have mp : 0 < M := by linarith
  have power : (x/r)^4 = r⁻¹^3 := by
    rw [div_pow,e]
    field_simp
  have z := norm_pos_iff.mpr nr
  rw [FixedGap.fourth,FixedGap.fourth,power,e,norm_pow,norm_inv]
  have ub : ‖r‖^((1:ℝ)/6)+(‖r‖⁻¹^3)^((1:ℝ)/6) ≤ 1.43*M^((1:ℝ)/6) := by
    have low := lower le
    rcases le_total 1 ‖r‖ with hi|sm
    · rcases le_total (3^6) ‖r‖ with lg|md
      · have l : ‖r‖⁻¹^3 ≤ (1/27:ℝ)^6 := by
          have e := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3^6) lg
          rw [one_div] at e
          exact (pow_le_pow_left₀ (by positivity) e 3).trans (by norm_num)
        have v := rpow_le_rpow (by positivity) l (by norm_num : (0:ℝ) ≤ 1/6)
        rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/27),show ((6:ℕ):ℝ)*(1/6)=1 by norm_num,rpow_one] at v
        linarith only [v,scale le z.le (FixedGap.root_large h hx hi),low]
      have l : ‖r‖⁻¹^3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hi)
      have v := rpow_le_rpow z.le md (by norm_num : (0:ℝ) ≤ 1/6)
      rw [← rpow_natCast_mul (by norm_num),show ((6:ℕ):ℝ)*(1/6)=1 by norm_num,rpow_one] at v
      linarith only [v,rpow_le_one (by positivity) l (by norm_num : (0:ℝ) ≤ 1/6),low]
    · have l := root_small h hx sm le
      linarith only [low,rpow_le_one z.le sm (by norm_num : (0:ℝ) ≤ 1/6),
        rpow_le_rpow (by positivity) l (by norm_num : (0:ℝ) ≤ 1/6)]
  have g := log_le_log (by positivity) ub
  rw [log_mul (by norm_num) (by positivity),log_rpow mp] at g
  linarith


theorem main_arch {v : Qbar} {r : Fin 4 → Qbar} {a : Idx → Qbar}
    (h : Lift X Y Z v) (f : Four (coeff v) r) (ha : ∀ i, a i^4 = signed r i)
    (big : 2^12 ≤ M) (hx : (X.natAbs:ℝ)/Z.natAbs ≤ M^2)
    (i : Idx) (σ : Qbar →+* ℂ) :
    log (‖σ (a i)‖^((2:ℝ)/hex.n)+‖σ (a i/signed r i)‖^((2:ℝ)/hex.n)) ≤
        log 1.43 + log M/6 := by
  rw [map_div₀]
  have z : σ (a i)^4 = σ (signed r i) := by rw [← map_pow,ha]
  have u := (f.fiber i.2).map σ
  have w := ((f.flip (coeff_sum v)).fiber i.2).map σ
  rw [map_coeff] at u w
  unfold signed at z ⊢
  split_ifs at z ⊢
  · exact archimedean u (coefficient (h.map σ) big hx) big z
  · exact archimedean w (coefficient (h.flip.map σ) big hx) big z

end Limits
