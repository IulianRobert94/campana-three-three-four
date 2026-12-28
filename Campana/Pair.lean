/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Separation
import OAI.NumberTheory.Beal.Cyclic.Shape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The high entry is substantially smaller than the three-full entry. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Limits
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Real
open FixedGap.TwoPoints (level pair distinct)
variable {X Y Z : ℤ} {p : Nat.Primes} {M : ℝ}

private theorem arch_term {u : ℂ} (s : Data X Y Z) (h : Lift X Y Z u) (big : 2 ≤ M)
    (hx : (X.natAbs:ℝ)/Z.natAbs ≤ M^2) :
    log (‖1+u‖^((2:ℝ)/hex.n)+‖u-1‖^((2:ℝ)/hex.n)) ≤ log 2 + 2/3*log (M+1.25) := by
  have eq : u^2 = 1 + (-(X:ℂ)/Z) := by linear_combination h.second
  have rb : ‖u‖^2 ≤ 1 + (X.natAbs:ℝ)/Z.natAbs := by
    rw [← norm_pow,eq]
    simpa [norm_div] using norm_add_le (1:ℂ) (-(X:ℂ)/Z)
  have size : ‖u‖ ≤ M+0.25 := by nlinarith
  have term {z : ℂ} (hz : ‖z‖ ≤ M+1.25) :
      ‖z‖^((2:ℝ)/hex.n) ≤ (M+1.25)^((2:ℝ)/3) := by
    simp only [Shape.n,Nat.cast_ofNat]
    exact rpow_le_rpow (norm_nonneg _) hz (by norm_num)
  have a := norm_add_le (1:ℂ) u
  have b := norm_sub_le u 1
  rw [norm_one] at a b
  have v := term (by linarith : ‖1+u‖ ≤ M+1.25)
  have w := term (by linarith : ‖u-1‖ ≤ M+1.25)
  have lt : 0 < ‖1+u‖^((2:ℝ)/hex.n)+‖u-1‖^((2:ℝ)/hex.n) := by
    have p' := norm_pos_iff.mpr (distinct s h).2
    positivity
  have conclusion := log_le_log lt ((add_le_add v w).trans_eq
    (by ring : _ = 2*(M+1.25)^((2:ℝ)/3)))
  rwa [log_mul (by norm_num) (by positivity),log_rpow (by positivity)] at conclusion

private theorem gain_sum : HasPrimeSum (gain Z)
    (0.03329*log Z.natAbs - tariff Z*log 2 - log 3/2) :=
  (((HasPrimeSum.factorization Z.natAbs).const_mul 0.03329).sub (HasPrimeSum.two.const_mul (tariff Z))).sub
    (HasPrimeSum.three.div_const 2)

private theorem expense :
    log 2 + hex.delta + max 0 (log 3 + budget level) + log 2 + log 3/2 ≤ 2.974 := by
  unfold delta budget level
  rw [max_def]
  split_ifs <;> norm_num [Shape.e] <;> beal_num

theorem charged (s : Data X Y Z) (o : Deep X Y Z) (hz : 145*log 2 ≤ log Z.natAbs)
    (big : 2 ≤ M) (hx : (X.natAbs:ℝ)/Z.natAbs ≤ M^2) :
    0.03329*log Z.natAbs ≤ 2/3*log (M+1.25) + 2.974 - (1-tariff Z)*log 2 := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq ((Y:Qbar)/Z) (by decide : 0 < 2)
  have h := s.lift hv
  obtain ⟨u,hu⟩ := hex.exists_root Qbar
  obtain ⟨R,hcard,stable,avoid,mem⟩ := pair s h u
  have cap : HasPrimeSum (limit Z) (log 2-log Z.natAbs/3) :=
    HasPrimeSum.two.sub ((HasPrimeSum.factorization Z.natAbs).div_const 3)
  have ge := Brocard.spectral_input hex u R (fun _ : Unit => 1+v) (fun _ => v-1)
    level (log 2 + 2/3*log (M+1.25)) (gain Z) (limit Z)
    hu stable avoid (fun _ => mem) (by norm_num [level]) gain_sum.fin cap.fin
    (by
      intro _ σ
      rw [map_add,map_sub,map_one]
      exact arch_term s (h.map σ) big hx) (by
      intro p σ
      obtain ⟨g,b,c,d⟩ := at_pair (p:=p) s (h.map σ) o
      refine ⟨fun _ => g,?_,?_⟩
      · intro _
        rw [map_add,map_sub,map_one]
        exact ⟨b,c⟩
      · simpa [map_add,map_sub] using d) (by
      rw [cap.eq]
      have l : 0 ≤ log (M+1.25) := log_nonneg (by linarith)
      linarith only [hz,l,log_two_gt_d9])
  have rc : 0 < R.card := Finset.card_pos.mpr ⟨_,mem⟩
  have frame : log ((hex.n:ℝ)*R.card/2) ≤ log 3 := by
    apply log_le_log
    · have hp := hex.n_pos
      positivity
    · have bound : (R.card:ℝ) ≤ 2 := by exact_mod_cast hcard
      norm_num [Shape.n]
      linarith
  have cmp := max_le_max (le_refl (0:ℝ)) (add_le_add_left frame (budget level))
  rw [gain_sum.eq] at ge
  linarith only [ge,cmp,expense]


theorem comparison (s : Data X Y Z) (o : Deep X Y Z) (hz : 145*log 2 ≤ log Z.natAbs)
    (big : 2 ≤ M) (hx : (X.natAbs:ℝ)/Z.natAbs ≤ M^2) :
    0.03329*log Z.natAbs ≤ 2/3*log (M+2) + 2.974 := by
  have v := charged s o hz big hx
  have l := log_le_log (by linarith : 0 < M+1.25) (show M+1.25 ≤ M+2 by norm_num)
  unfold tariff at v
  split at v <;> linarith only [v,l,log_two_gt_d9]

theorem near (s : Data X Y Z) (o : Deep X Y Z) (hz : 145*log 2 ≤ log Z.natAbs)
    (even : 2 ∣ Z.natAbs) : 3^2 < (X.natAbs:ℝ)/Z.natAbs := by
  by_contra! h
  have v := charged s o hz (by norm_num) h
  rw [tariff,ite_eq_left even] at v
  have l : log (3+1.25)<1.45 := by beal_num
  linarith only [hz,v,l,log_two_gt_d9]

theorem complementary (s : Data X Y Z) (o : Deep X Y Z) (hz : 200*log 2 ≤ log Z.natAbs)
    (big : 2^9 ≤ M) (hx : (X.natAbs:ℝ)/Z.natAbs ≤ M^2) :
    0.03329*log Z.natAbs ≤ 2/3*log M + 2.98 := by
  have mp : 0 < M := by linarith
  have a := comparison s o (by linarith only [hz,log_two_gt_d9]) (by linarith) hx
  have b := log_le_log (by linarith : 0 < M+2) (show M+2 ≤ 1.005*M by linarith)
  rw [log_mul (by norm_num) mp.ne'] at b
  have c : log 1.005 < 0.005 := by beal_num
  linarith only [a,b,c]

theorem dominates (s : Data X Y Z) (o : Deep X Y Z) (hz : 210*log 2 ≤ log Z.natAbs) :
    14^2 < (X.natAbs:ℝ)/Z.natAbs := by
  by_contra! h
  have q := comparison s o (by linarith only [hz,log_two_gt_d9]) (by norm_num) h
  rw [show (14:ℝ)+2=2^4 by norm_num,log_pow,Nat.cast_ofNat] at q
  linarith only [hz,q,log_two_gt_d9]

theorem separated (s : Data X Y Z) (o : Deep X Y Z) (hz : 350*log 2 ≤ log Z.natAbs) :
    0.03329*log Z.natAbs ≤ (log X.natAbs-log Z.natAbs)/3+2.98 := by
  have x : (0:ℝ) < X.natAbs := by exact_mod_cast Int.natAbs_pos.mpr s.hx
  have z : (0:ℝ) < Z.natAbs := by exact_mod_cast Int.natAbs_pos.mpr s.hz
  have cmp : 0 < (X.natAbs:ℝ)/Z.natAbs := by positivity
  have gz : 200*log 2 ≤ log Z.natAbs := by linarith only [hz,log_two_gt_d9]
  rcases le_total (((2:ℝ)^9)^2) ((X.natAbs:ℝ)/Z.natAbs) with big|small
  · have u := complementary s o gz (Real.le_sqrt_of_sq_le big) (Real.sq_sqrt cmp.le).ge
    rw [log_sqrt cmp.le,log_div x.ne' z.ne'] at u
    linarith only [u]
  have u := complementary s o gz (le_refl ((2:ℝ)^9)) small
  rw [log_pow,Nat.cast_ofNat] at u
  linarith only [u,hz,log_two_gt_d9]

end Limits
