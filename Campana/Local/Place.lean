/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Taylor
public import OAI.NumberTheory.Transcendence.Arith.Place.Padic
public import OAI.NumberTheory.Transcendence.Arith.Place.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The normalized value group and the uniformizer of the place defined by an embedding. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LocalJet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open NumberField OAI.NumberTheory.Transcendence.Arith
open Campana (Taylor)

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {σ : K →+* PadicAlgCl p.val}

def place (σ : K →+* PadicAlgCl p.val) : FinPlace K := (PPlace.ofHom p.val σ).val
def ram (σ : K →+* PadicAlgCl p.val) : ℕ := (place σ).e

theorem ram_pos (σ : K →+* PadicAlgCl p.val) : 0 < ram σ := (place σ).e_pos

theorem ram_le (σ : K →+* PadicAlgCl p.val) : ram σ ≤ Module.finrank ℚ K := by
  apply le_trans _ (Place.deg_le_finrank (.fin (place σ)))
  exact Nat.le_mul_of_pos_right _ (place σ).f_pos

theorem ram_real (σ : K →+* PadicAlgCl p.val) : 0 < (ram σ:ℝ) := by
  exact_mod_cast ram_pos σ

theorem residue_prime (σ : K →+* PadicAlgCl p.val) : (place σ).resPrime.val = p.val :=
  (PPlace.ofHom p.val σ).property

theorem norm_at (σ : K →+* PadicAlgCl p.val) (x : K) :
    (place σ).abv x = ‖σ x‖ := PPlace.abv_ofHom p.val σ x

theorem bound_iff (σ : K →+* PadicAlgCl p.val) (x : K) :
    VBound p.val (σ x) 0 ↔ (place σ).abv x ≤ 1 := by
  rw [VBound,neg_zero,Real.rpow_zero,norm_at]

theorem exact_iff (σ : K →+* PadicAlgCl p.val) (x : K) :
    VExact p.val (σ x) 0 ↔ (place σ).abv x = 1 := by
  rw [VExact,neg_zero,Real.rpow_zero,norm_at]

theorem ring_int (σ : K →+* PadicAlgCl p.val) (x : 𝓞 K) :
    VBound p.val (σ x) 0 := (bound_iff σ _).mpr ((place σ).abv_le_one x)

theorem fraction {x : K} (h : VBound p.val (σ x) 0) :
    ∃ a b : 𝓞 K, VExact p.val (σ b) 0 ∧ x*(b:K)=(a:K) := by
  have v := ((place σ).abv_le_one_iff x).mp ((bound_iff σ x).mp h)
  obtain ⟨a,b,t⟩ := (place σ).exists_primeCompl_mul_eq_of_integer x v
  exact ⟨a,b.val,(exact_iff σ _).mpr (((place σ).abv_eq_one_iff b.val).mpr b.property),t⟩

private theorem scale (σ : K →+* PadicAlgCl p.val) (x : K) (n : ℤ)
    (h : (place σ).abv x = (place σ).step ^ n) :
    VExact p.val (σ x) (-n/(ram σ:ℝ)) := by
  rw [VExact,← norm_at,h,FinPlace.step,residue_prime,← Real.rpow_intCast,
    ← Real.rpow_mul (by positivity)]
  unfold ram
  congr 1
  ring

theorem discrete {x : K} (hx : x ≠ 0) :
    ∃ n : ℤ, VExact p.val (σ x) (n/(ram σ:ℝ)) := by
  have e := (place σ).abv_eq_step hx
  refine ⟨-WithZero.log ((place σ).valuation K x),?_⟩
  rw [Int.cast_neg]
  exact scale σ x _ e

theorem generator (σ : K →+* PadicAlgCl p.val) :
    ∃ z : K, VExact p.val (σ z) (1/(ram σ:ℝ)) := by
  obtain ⟨z,h⟩ := (place σ).exists_abv_eq_step_zpow (-1)
  exact ⟨z,by simpa only [Int.cast_neg,Int.cast_one,neg_neg] using scale σ z _ h⟩

end LocalJet
