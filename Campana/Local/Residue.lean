/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Local.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! A sufficiently large power of the residue cardinality fixes the residue and kills the first-order error. -/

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

def card (σ : K →+* PadicAlgCl p.val) := p.val ^ (place σ).f

theorem ram_frac (σ : K →+* PadicAlgCl p.val) : 0 < 1/(ram σ:ℝ) :=
  one_div_pos.mpr (ram_real σ)

private theorem residue_int (σ : K →+* PadicAlgCl p.val) (M : ℕ) (u : 𝓞 K) :
    VBound p.val ((σ u)^(card σ ^ M) - σ u) (1/(ram σ:ℝ)) := by
  let v := place σ
  let _ := Ideal.Quotient.field v.asIdeal
  let _ := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have cq : Fintype.card (𝓞 K ⧸ v.asIdeal) = card σ := by
    rw [← Nat.card_eq_fintype_card]
    change Ideal.absNorm v.asIdeal = _
    rw [v.absNorm_eq,show v.resPrime.val = p.val from residue_prime σ]
    rfl
  have b : u^(card σ ^ M)-u ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_pow,← cq,FiniteField.pow_card_pow,sub_self]
  have c := (v.mem_pow_iff (u^(card σ ^ M)-u) 1).mp (by rwa [pow_one])
  rw [show v = place σ from rfl,norm_at,RingOfIntegers.coe_eq_algebraMap,map_sub,map_pow,
    map_sub,map_pow,FinPlace.step,residue_prime,Nat.cast_one,zpow_neg,zpow_one] at c
  rw [VBound,one_div,Real.rpow_neg (by positivity)]
  exact c

theorem residue (σ : K →+* PadicAlgCl p.val) (M : ℕ) {u : K} (hu : VBound p.val (σ u) 0) :
    VBound p.val ((σ u)^(card σ ^ M) - σ u) (1/(ram σ:ℝ)) := by
  obtain ⟨a,b,v,e⟩ := fraction hu
  have t := congrArg σ e
  rw [map_mul] at t
  have r := residue_int σ M a
  have s := hu.mul (residue_int σ M b)
  rw [zero_add] at s
  rw [← t,mul_pow] at r
  have d := v.pow (card σ ^ M)
  rw [mul_zero] at d
  apply d.cancel_left
  rw [zero_add]
  apply (r.sub s).congr
  ring

theorem Bounded.digit (h : Bounded σ J M) {u : K} (hu : VExact p.val (σ u) 0) :
    ∃ z : K, VExact p.val (σ z) 0 ∧ VBound p.val (J.D (σ z)) 0 ∧
      VBound p.val (σ (u-z)) (1/(ram σ:ℝ)) := by
  let n := card σ^M
  have hn : p.val^M ∣ n := pow_dvd_pow_of_dvd (dvd_pow_self _ (place σ).f_pos.ne') M
  have v : VBound p.val (n:PadicAlgCl p.val) M := by
    obtain ⟨a,t⟩ := hn
    rw [t,Nat.cast_mul,Nat.cast_pow]
    simpa only [mul_one,add_zero] using
      ((VExact.self (p:=p.val)).pow M).bound.mul (JBound.natCast a).val
  refine ⟨u^n,?_,?_,?_⟩
  · rw [map_pow]
    simpa only [mul_zero] using hu.pow n
  · rw [map_pow]
    have a := ((Taylor.self J le_rfl hu.bound).pow n).err
    rw [mul_zero,sub_zero] at a
    have d := (v.coe.mul ((hu.pow (n-1)).coe.bound)).mul (h u hu.bound)
    rw [mul_zero,add_zero,add_neg_cancel] at d
    simp only [PadicComplex.coe_eq,map_pow,map_natCast] at a d
    exact (a.add d).congr (by ring)
  · rw [map_sub,map_pow]
    apply (residue σ M hu.bound).neg.congr
    unfold n
    ring

end LocalJet
