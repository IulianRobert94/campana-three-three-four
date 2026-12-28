/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Local.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! A bound for the parameter and both active signs from two small defining polynomials. -/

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
variable {J : Jet p.val} {M : ℕ}

open IntermediateField Polynomial

def budget (N : ℕ) (p : Nat.Primes) : ℝ := 1 + (Nat.log p.val N:ℝ)

theorem loss_le {N : ℕ} (σ : K →+* PadicAlgCl p.val) (h : Module.finrank ℚ K ≤ N) :
    loss σ ≤ budget N p := by
  have a := (Nat.le_of_dvd (ram_pos σ) (pow_padicValNat_dvd (p:=p.val))).trans ((ram_le σ).trans h)
  have t := Nat.le_log_of_pow_le p.property.one_lt a
  exact add_le_add (le_refl 1) (by exact_mod_cast t)

def Sharp (x : PadicAlgCl p.val) (L : ℝ) :=
  ∀ {m : ℝ}, VExact p.val x m → JExact x m (m-L)

structure Control (x : PadicAlgCl p.val) (L : ℝ) : Prop where
  ordinary : Sharp x L
  minus : Sharp (x-1) L
  plus : Sharp (x+1) L

theorem control_field {N : ℕ} (σ : K →+* PadicAlgCl p.val) (h : Module.finrank ℚ K ≤ N)
    (x : K) : Control (σ x) (budget N p) := by
  have v (t : K) : Sharp (σ t) (budget N p) :=
    fun a => (relative a).mono (sub_le_sub_left (loss_le σ h) _)
  refine ⟨v x,?_,?_⟩
  · rw [← map_one σ,← map_sub]; exact v (x-1)
  · rw [← map_one σ,← map_add]; exact v (x+1)

theorem rank_one {F : Type} [Field F] [Algebra F Qbar] {P : F[X]} (f : P ≠ 0)
    {x : Qbar} (h : aeval x P = 0) : Module.finrank F F⟮x⟯ ≤ P.natDegree := by
  have hu : IsIntegral F x := IsAlgebraic.isIntegral (show IsAlgebraic F x from ⟨P,f,h⟩)
  rw [IntermediateField.adjoin.finrank hu]
  exact natDegree_le_of_dvd (minpoly.dvd F x h) f

theorem tower {F : Type} [Field F] [Algebra F Qbar] [NumberField F]
    {P : F[X]} (f : P ≠ 0) {x : Qbar} (h : aeval x P = 0)
    {N : ℕ} (size : Module.finrank ℚ F * P.natDegree ≤ N)
    (σ : Qbar →+* PadicAlgCl p.val) : Control (σ x) (budget N p) := by
  have hu : IsIntegral F x := IsAlgebraic.isIntegral (show IsAlgebraic F x from ⟨P,f,h⟩)
  let _ := IntermediateField.adjoin.finiteDimensional hu
  let _ := FiniteDimensional.trans ℚ F F⟮x⟯
  let _ : NumberField F⟮x⟯ := NumberField.mk
  have d : Module.finrank ℚ F⟮x⟯ ≤ N := by
    rw [← Module.finrank_mul_finrank ℚ F F⟮x⟯]
    exact (Nat.mul_le_mul_left _ (rank_one f h)).trans size
  exact control_field (σ.comp (algebraMap F⟮x⟯ Qbar)) d (AdjoinSimple.gen F x)

end LocalJet
