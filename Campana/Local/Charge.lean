/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Local.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Distinct nonzero derivative terms have distinct orders. The initial term has integral order and every later term has a fractional part. -/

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
variable {x z : K} {n : ℕ}

def loss (σ : K →+* PadicAlgCl p.val) : ℝ := 1 + (padicValNat p.val (ram σ):ℝ)

theorem loss_ge (σ : K →+* PadicAlgCl p.val) : 1 ≤ loss σ := by
  unfold loss; exact le_add_of_nonneg_right (by positivity)

def term (σ : K →+* PadicAlgCl p.val) (n : ℕ) :=
  level σ n + (padicValNat p.val (n%ram σ):ℝ)

theorem congruent (σ : K →+* PadicAlgCl p.val) {a b k l : ℕ}
    (h : level σ a + (k:ℝ) = level σ b + (l:ℝ)) : a % ram σ = b % ram σ := by
  have t := congrArg (· *(ram σ:ℝ)) h
  simp only [level,add_mul,div_mul_cancel₀ _ (ram_real σ).ne'] at t
  have e : a+k*ram σ=b+l*ram σ := by exact_mod_cast t
  have e0 := congrArg (· % ram σ) e
  simpa only [Nat.add_mul_mod_self_right] using e0

structure Charge (σ : K →+* PadicAlgCl p.val) (n : ℕ) (u : PadicAlgCl p.val) : Prop where
  ord : ∃ c : ℝ, VExact p.val u c ∧ c ≤ loss σ ∧
    (c = loss σ ∨ ∃ j < n, c = term σ j)

theorem new_term {b : ℝ} (h : b = loss σ ∨ ∃ j < n, b = term σ j)
    (hi : n%ram σ ≠ 0) : b ≠ term σ n := by
  intro v
  rcases h with a|⟨j,hj,a⟩
  · have c : level σ n + (padicValNat p.val (n%ram σ):ℝ) =
        level σ 0 + ((1+padicValNat p.val (ram σ):ℕ):ℝ) := by
      rw [level_zero,zero_add,Nat.cast_add,Nat.cast_one]
      exact v.symm.trans a
    have d := congruent σ c
    rw [Nat.zero_mod] at d
    contradiction
  · have c := a.symm.trans v
    unfold term at c
    have d := congruent σ c
    rw [d] at c
    have t := add_right_cancel c
    rw [level,level,div_left_inj' (ram_real σ).ne'] at t
    exact hj.ne (by exact_mod_cast t)

namespace Charge
variable {u : PadicAlgCl p.val}

theorem init (v : VExact p.val (σ z) (1/(ram σ:ℝ))) :
    Charge σ (ram σ) ((ram σ:PadicAlgCl p.val)*(σ z)^(ram σ)) := by
  have a := (VExact.natCast (p:=p.val) (ram_pos σ).ne').mul (v.pow (ram σ))
  have b := ram_real σ
  rw [show (ram σ:ℝ)*(1/(ram σ:ℝ))=1 by field_simp,add_comm] at a
  exact ⟨_,a,le_rfl,.inl rfl⟩

theorem skip (a : Charge σ n u) : Charge σ (n+1) u := by
  obtain ⟨c,v,h,t⟩ := a.ord
  refine ⟨c,v,h,?_⟩
  rcases t with e|⟨j,j0,e⟩
  · exact .inl e
  · exact .inr ⟨j,by omega,e⟩

theorem update (a : Charge σ n u) {d : K} (vd : VExact p.val (σ d) (level σ n)) :
    Charge σ (n+1) (u-((n%ram σ:ℕ):PadicAlgCl p.val)*σ d) := by
  by_cases hi : n%ram σ=0
  · rw [hi,Nat.cast_zero,zero_mul,sub_zero]
    exact a.skip
  obtain ⟨b,v,h,t⟩ := a.ord
  have e := (VExact.natCast (p:=p.val) hi).mul vd
  rw [add_comm] at e
  change VExact _ _ (term σ n) at e
  rcases lt_or_gt_of_ne (new_term t hi) with l|l
  · refine ⟨b,v.sub_of_lt e.bound l,h,?_⟩
    rcases t with g|⟨j,j0,g⟩
    · exact .inl g
    · exact .inr ⟨j,by omega,g⟩
  · have k := (e.sub_of_lt v.bound l).neg
    rw [neg_sub] at k
    exact ⟨_,k,l.le.trans h,.inr ⟨n,by omega,rfl⟩⟩

end Charge

end LocalJet
