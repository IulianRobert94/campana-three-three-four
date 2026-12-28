/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import OrderBound.Ratio
import OAI.NumberTheory.Beal.Cyclic.Shape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Separation by a factor of 1024, without an external comparison. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace OrderBound
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

namespace Ratio
open Real
variable {X Y Z : ℤ}

private theorem expense :
    log 2 + hex.delta + max 0 (log 3 + budget (7/4)) + log 3/2 ≤ 2.367 := by
  unfold delta budget
  rw [max_def]
  split_ifs <;> norm_num [Shape.e] <;> beal_num

theorem log_base (s : Problem X Y Z) : 145 * log 2 ≤ log Z.natAbs := by
  have b : (2:ℝ)^145 ≤ Z.natAbs := by exact_mod_cast s.base
  have t := log_le_log (by positivity) b
  rw [log_pow] at t
  rw [Nat.cast_ofNat] at t
  exact t

theorem ratio_bound (s : Problem X Y Z) (hi : Y.natAbs ≤ X.natAbs) :
    0.7363*log Z.natAbs ≤ 2/3*log X.natAbs + 2.367 := by
  have x : 0 < (X.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr s.hx
  have y : 0 < (Y.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr s.hy
  have u : (Y.natAbs:ℝ) ≤ X.natAbs := by exact_mod_cast hi
  have z : (Z.natAbs:ℝ) ≤ 2*X.natAbs := by
    exact_mod_cast (show Z.natAbs ≤ 2*X.natAbs by have := s.sum; omega)
  have size := log_le_log (by exact_mod_cast Int.natAbs_pos.mpr s.hz : (0:ℝ) < Z.natAbs) z
  rw [log_mul (by norm_num) x.ne'] at size
  obtain ⟨w,hw⟩ := hex.exists_root Qbar
  obtain ⟨R,hcard,stable,avoid,mem⟩ := envelope s w
  have pay : HasPrimeSum (fun p => 0.7363*ν p Z - γ p/2) (0.7363*log Z.natAbs - log 3/2) :=
    ((HasPrimeSum.factorization Z.natAbs).const_mul 0.7363).sub (HasPrimeSum.three.div_const 2)
  have cap := HasPrimeSum.zero
  have ge := Brocard.spectral_input hex w R (fun _ : Unit => -(X:Qbar)) (fun _ => (Y:Qbar))
    (7/4) (log 2 + 2/3*log X.natAbs) (fun p => 0.7363*ν p Z - γ p/2) (fun _ => 0)
    hw stable avoid (fun _ => mem) (by norm_num) pay.fin cap.fin
    (by
      intro _ σ
      simp only [map_neg,map_intCast,norm_neg,Complex.norm_intCast,Shape.n,Nat.cast_ofNat]
      have v := rpow_le_rpow y.le u (by norm_num : (0:ℝ) ≤ 2/3)
      have t := log_le_log (by positivity)
        ((add_le_add (le_refl ((X.natAbs:ℝ)^(2/3:ℝ))) v).trans_eq
         (by ring : _ = 2*(X.natAbs:ℝ)^(2/3:ℝ)))
      rw [log_mul (by norm_num) (by positivity),log_rpow x] at t
      simpa using t)
    (by
      intro p σ
      obtain ⟨a,b⟩ := local_gain s p
      refine ⟨fun _ => 0.7363*ν p Z - γ p/2,?_,?_⟩
      · intro _
        rw [map_neg,map_intCast,map_intCast]
        exact ⟨a,b.le⟩
      · simp [map_neg,map_intCast,b])
    (by
      rw [cap.eq]
      linarith only [size,log_base s,log_two_gt_d9])
  have rc : 0 < R.card := Finset.card_pos.mpr ⟨_,mem⟩
  have frame : log ((hex.n:ℝ)*R.card/2) ≤ log 3 := by
    apply log_le_log
    · have hp := hex.n_pos
      positivity
    · have bound : (R.card:ℝ) ≤ 2 := by exact_mod_cast hcard
      norm_num [Shape.n]
      linarith
  have cmp := max_le_max (le_refl (0:ℝ)) (add_le_add_left frame (budget (7/4)))
  rw [pay.eq] at ge
  linarith only [ge,cmp,expense]

theorem separation (s : Problem X Y Z) (hi : Y.natAbs ≤ X.natAbs) :
    2^10 * Z.natAbs < X.natAbs := by
  have x : 0 < (X.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr s.hx
  have z : 0 < (Z.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr s.hz
  suffices v : (2:ℝ)^10 * Z.natAbs < X.natAbs by exact_mod_cast v
  apply (log_lt_log_iff (by positivity) x).mp
  rw [log_mul (by positivity) z.ne', log_pow]
  rw [Nat.cast_ofNat]
  linarith only [ratio_bound s hi,log_base s,log_two_gt_d9]

end Ratio
end OrderBound
