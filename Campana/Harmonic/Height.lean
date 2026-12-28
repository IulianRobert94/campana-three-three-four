/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Harmonic.Arch
public import OAI.NumberTheory.Beal.Cyclic.Shape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The two opposite pairs jointly see the full height up to a factor of two. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Campana (Primitive)
open Real

variable {U M : ℕ} {X Y Z : ℤ}

private theorem expense :
    10*(hex.delta + max 0 (log 60+budget 4)) + 116.8*log 2 + 75*log 3 <
      (2/15)*(2210*log 2) := by
  unfold delta budget
  rw [max_def]
  split_ifs <;> norm_num [Shape.e] <;> beal_num

private theorem close {x : ℤ} (m : 0 < M) (e : M ≤ 2*x.natAbs) :
    log M-log 2 ≤ log x.natAbs := by
  have v : (0:ℝ) < M := by exact_mod_cast m
  have g : (0:ℝ) < x.natAbs := by exact_mod_cast (show 0 < x.natAbs by omega)
  have f := log_le_log v (show (M:ℝ) ≤ 2*x.natAbs by exact_mod_cast e)
  rw [log_mul (by norm_num) g.ne'] at f
  linarith

theorem height (both : Bool) (s : Primitive U X Y Z)
    (hx : X.natAbs ≤ M) (hy : Y.natAbs ≤ M) (hz : Z.natAbs ≤ M)
    (l : M ≤ 2*(mark both X Z).natAbs) (d : M ≤ 2*(mark both Y Z).natAbs) :
    log M < 2210*log 2 + 150*log U := by
  have lu := log_nonneg (show (1:ℝ) ≤ U by exact_mod_cast s.pos)
  by_contra! h
  have x : (X:Qbar) ≠ 0 := by exact_mod_cast s.hx
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (-2:Qbar) (by decide : 0 < 2)
  obtain ⟨r,f⟩ := ten hw x (Z:Qbar)
  choose c t using fun i => point_of_eq s.toData hw (f.over i)
  choose b e using fun i => IsAlgClosed.exists_pow_nat_eq (c i)⁻¹ (by decide : 0 < 10)
  have g i : c i * b i^10=1 := by rw [e,mul_inv_cancel₀ (t i).ne]
  obtain ⟨u,hu⟩ := hex.exists_root Qbar
  obtain ⟨R,hcard,stable,avoid,mem⟩ := f.frame s.toData both u
  have inside i : (num both (r i)*b i)/(den both (r i)*b i) ∈ R := by
    rw [ratio both _ (scale_ne (g i))]
    exact mem i
  have y := finite_sum U (mark both X Z) (mark both Y Z)
  have ge := Brocard.spectral_input hex u R (fun i => num both (r i)*b i)
    (fun i => den both (r i)*b i) 4 (2*log 2+log M/15)
    (finiteGain U (mark both X Z) (mark both Y Z)) δ
    hu stable avoid inside (by norm_num) y.fin HasPrimeSum.two.fin
    (fun i σ => arch both s.toData (t i) (g i) hx hy hz σ) (packet both s f t g)
    (by unfold δ; rw [HasPrimeSum.two.eq]; linarith only [h,lu,log_two_gt_d9])
  have rc : 0 < R.card := Finset.card_pos.mpr ⟨_,mem 0⟩
  have up : log ((hex.n:ℝ)*R.card/2) ≤ log 60 := by
    apply log_le_log
    · have hp := hex.n_pos
      positivity
    · have k : (R.card:ℝ) ≤ 40 := by exact_mod_cast hcard
      norm_num [Shape.n]
      linarith
  have cmp := max_le_max (le_refl (0:ℝ)) (add_le_add_left up (budget 4))
  rw [y.eq] at ge
  have pos := (Int.natAbs_pos.mpr s.hx).trans_le hx
  linarith only [ge,cmp,expense,h,close pos l,close pos d]

theorem cutoff (s : Primitive U X Y Z) :
    max X.natAbs (max Y.natAbs Z.natAbs) < 2^2210 * U^150 := by
  let M := max X.natAbs (max Y.natAbs Z.natAbs)
  have x : X.natAbs ≤ M := le_max_left ..
  have y : Y.natAbs ≤ M := le_trans (le_max_left ..) (le_max_right ..)
  have z : Z.natAbs ≤ M := le_trans (le_max_right ..) (le_max_right ..)
  by_contra! g
  have u : (0:ℝ) < U := by exact_mod_cast s.pos
  have e : (2:ℝ)^2210 * U^150 ≤ M := by exact_mod_cast g
  have a := log_le_log (by positivity) e
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at a
  by_cases v : M ≤ 2*Z.natAbs
  · exact (height false s x y z v v).not_ge a
  have sum := s.sum
  exact (height true s x y z (by change M ≤ 2*X.natAbs; omega)
    (by change M ≤ 2*Y.natAbs; omega)).not_ge a

end Harmonic
