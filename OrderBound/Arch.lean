/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import OrderBound.Ledger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Balancing the two archimedean root ranges by the exponent 5/24. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace OrderBound
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Real
variable {r x B : ℂ} {M : ℝ}

private theorem root_large (h : Fiber B r) (hx : ‖B‖ ≤ 16*M) (hr : 1 ≤ ‖r‖) :
    ‖r‖ ≤ 16*M + 53 := by
  have eq : r^4 = B*r^3-8*r^3-18*r^2+27 := by
    unfold Fiber at h
    linear_combination h
  have a : 1 ≤ ‖r‖^3 := one_le_pow₀ hr
  have b := pow_le_pow_right₀ hr (show 2 ≤ 3 by decide)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ‖r‖^3)
  calc
    _ = ‖r^4‖ := by rw [norm_pow]; ring
    _ ≤ ‖B*r^3‖+‖(8:ℂ)*r^3‖+‖(18:ℂ)*r^2‖+‖(27:ℂ)‖ := by
      rw [eq]
      exact (norm_add_le ..).trans (add_le_add_left
        ((norm_sub_le ..).trans (add_le_add_left (norm_sub_le ..) _)) _)
    _ ≤ (16*M + 53)*‖r‖^3 := by
      simp only [norm_mul,norm_pow]
      norm_num at hx ⊢
      nlinarith only [a,b,mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ ‖r‖^3)]

private theorem root_small (h : Fiber B r) (hx : ‖B‖ ≤ 16*M) (hM : 1024 ≤ M) :
    ‖r‖⁻¹^3 ≤ 0.6*M := by
  have eq : (27:ℂ) = r^4+8*r^3+18*r^2-B*r^3 := by
    unfold Fiber at h
    linear_combination -h
  have bd : ‖(27:ℂ)‖ ≤ ‖r^4‖ + ‖(8:ℂ)*r^3‖ + ‖(18:ℂ)*r^2‖ + ‖B*r^3‖ := by
    conv_lhs => rw [eq]
    exact (norm_sub_le ..).trans (add_le_add_left
      ((norm_add_le ..).trans (add_le_add_left (norm_add_le ..) _)) _)
  simp only [norm_mul,norm_pow] at bd
  norm_num at bd hx
  have pos := norm_pos_iff.mpr h.nonzero
  rw [inv_pow,inv_le_iff_one_le_mul₀ (by positivity)]
  rcases le_total ‖r‖ 0.12 with sm|lg
  · have a := pow_le_pow_left₀ pos.le sm 4
    have b := pow_le_pow_left₀ pos.le sm 2
    have c := pow_le_pow_left₀ pos.le sm 3
    linarith only [a,b,c,bd,mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ ‖r‖^3)]
  · have a := pow_le_pow_left₀ (by norm_num) lg 3
    nlinarith only [mul_le_mul hM a (by norm_num) (by linarith)]

private theorem balance {u v t : ℝ}
    (ht : 0 < t)
    (huv : u^108 = t^15) (hvu : v^108 = (t⁻¹^3)^19) (hM : 1024 ≤ M)
    (large : 1 ≤ t → t ≤ 16*M+53)
    (small : t⁻¹^3 ≤ 0.6*M) :
    u+v ≤ 1.149*M^((19:ℝ)/108) := by
  have mp : 0 < M := by linarith
  let R := M^((19:ℝ)/108)
  have hp : R^108 = M^19 := by
    unfold R
    rw [← Real.rpow_mul_natCast mp.le]
    norm_num
  have r : 3.38 ≤ R := by
    apply le_of_pow_le_pow_left₀ (show (108:ℕ) ≠ 0 by decide) (by unfold R; positivity)
    rw [hp]
    exact le_trans (by norm_num : (3.38:ℝ)^108 ≤ 1024^19) (pow_le_pow_left₀ (by norm_num) hM _)
  change u+v ≤ 1.149*R
  rcases le_total 1 t with big|sm
  · have vb : v ≤ 1 := by
      apply le_of_pow_le_pow_left₀ (show (108:ℕ) ≠ 0 by decide) (by norm_num)
      rw [hvu,one_pow]
      exact pow_le_one₀ (by positivity)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ big))
    rcases le_total t 1024 with low|high
    · have ub : u ≤ 2.62 := by
        apply le_of_pow_le_pow_left₀ (show (108:ℕ) ≠ 0 by decide) (by norm_num)
        rw [huv]
        exact le_trans (pow_le_pow_left₀ ht.le low _) (by norm_num)
      linarith
    have ub : u ≤ 1.138*R := by
      apply le_of_pow_le_pow_left₀ (show (108:ℕ) ≠ 0 by decide) (by linarith)
      rw [huv,mul_pow,hp]
      have m := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1024) hM 4
      have g : (16.1:ℝ)^15 ≤ 1.138^108*M^4 := by
        exact le_trans (by norm_num : (16.1:ℝ)^15 ≤ 1.138^108*1024^4)
          (mul_le_mul_of_nonneg_left m (by positivity))
      calc
        t^15 ≤ (16.1*M)^15 := pow_le_pow_left₀ ht.le (by linarith [large big]) _
        _ = 16.1^15*M^15 := mul_pow ..
        _ ≤ 1.138^108*M^4*M^15 := mul_le_mul_of_nonneg_right g (by positivity)
        _ = 1.138^108*M^19 := by ring
    have vl : v ≤ 0.026 := by
      apply le_of_pow_le_pow_left₀ (show (108:ℕ) ≠ 0 by decide) (by norm_num)
      rw [hvu]
      have f := one_div_le_one_div_of_le (by norm_num) high
      rw [one_div,one_div] at f
      exact le_trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) f 3) 19)
        (by norm_num)
    linarith
  · have ub : u ≤ 1 := by
      apply le_of_pow_le_pow_left₀ (show (108:ℕ) ≠ 0 by decide) (by norm_num)
      rw [huv,one_pow]
      exact pow_le_one₀ ht.le sm
    rcases le_total (t⁻¹^3) 352 with low|high
    · have vb : v ≤ 2.81 := by
        apply le_of_pow_le_pow_left₀ (show (108:ℕ) ≠ 0 by decide) (by norm_num)
        rw [hvu]
        exact le_trans (pow_le_pow_left₀ (by positivity) low _) (by norm_num)
      linarith
    have vb : v ≤ 0.915*R := by
      apply le_of_pow_le_pow_left₀ (show (108:ℕ) ≠ 0 by decide) (by linarith)
      rw [hvu,mul_pow,hp]
      have g : t⁻¹^3 ≤ 0.6*M := small
      refine (pow_le_pow_left₀ (by positivity) g 19).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have ul : u ≤ 0.77 := by
      apply le_of_pow_le_pow_left₀ (show (108:ℕ) ≠ 0 by decide) (by norm_num)
      rw [huv,show t^15 = (t^3)^5 by ring]
      rw [inv_pow] at high
      have hi : t^3 ≤ 352⁻¹ := by
        rwa [le_inv_comm₀ (by positivity) (by norm_num)]
      exact le_trans (pow_le_pow_left₀ (by positivity) hi 5) (by norm_num)
    linarith

private theorem powers (t : ℝ) (ht : 0 ≤ t) :
    (t^((2:ℝ)/hex.n))^108 = (t^24)^3 := by
  rw [← Real.rpow_mul_natCast ht]
  norm_num [Shape.n]
  ring

theorem arch (h : Fiber B r) (hx : ‖B‖ ≤ 16*M) (e : x^24 = r^5) (hM : 1024 ≤ M) :
    log (‖x‖^((2:ℝ)/hex.n) + ‖x/r‖^((2:ℝ)/hex.n)) ≤ 0.14 + 19/108*log M := by
  have nr := h.nonzero
  have nx : x ≠ 0 := fun eq => pow_ne_zero 5 nr (by rw [←e,eq,zero_pow (by decide)])
  have px := norm_pos_iff.mpr nx
  have pr := norm_pos_iff.mpr nr
  have mp : 0 < M := by linarith
  have u : (‖x‖^((2:ℝ)/hex.n))^108 = ‖r‖^15 := by
    rw [powers _ px.le,← norm_pow,e,norm_pow]
    ring
  have v : (‖x/r‖^((2:ℝ)/hex.n))^108 = (‖r‖⁻¹^3)^19 := by
    rw [powers _ (norm_nonneg _),← norm_pow,div_pow,e,norm_div,norm_pow,norm_pow]
    field_simp
  have b := balance pr u v hM (root_large h hx) (root_small h hx hM)
  have f := log_le_log (by positivity) b
  rw [log_mul (by norm_num) (by positivity),log_rpow mp] at f
  have l : log 1.149 ≤ 0.14 := by beal_num
  linarith

theorem bound_at {X Z : ℤ} {r a : Qbar} (h : Fiber (branch Qbar X Z) r)
    (e : a^24 = r^5) (σ : Qbar →+* ℂ) (hM : 1024 ≤ (X.natAbs:ℝ)/Z.natAbs) :
    log (‖σ a‖^((2:ℝ)/hex.n) + ‖σ (a/r)‖^((2:ℝ)/hex.n)) ≤
      0.14 + 19/108*log ((X.natAbs:ℝ)/Z.natAbs) := by
  have v := h.map σ
  rw [branch_map] at v
  rw [map_div₀]
  apply arch v _ _ hM
  · simp only [branch,norm_mul,norm_pow,norm_div]
    norm_num
  · rw [← map_pow,e,map_pow]

end OrderBound
