/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Local.Place
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! A qualitative bound for the approximate derivation on the valuation ring. This uses only a finite integral basis. -/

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

def Bounded (σ : K →+* PadicAlgCl p.val) (J : Jet p.val) (M : ℕ) :=
  ∀ x : K, VBound p.val (σ x) 0 → VBound p.val (J.D (σ x)) (-(M:ℝ))

private theorem exists_order (p : Nat.Primes) (z : ℂ_[p.val]) :
    ∃ B : ℕ, VBound p.val z (-(B:ℝ)) := by
  by_cases e : z=0
  · rw [e]; exact ⟨0,VBound.zero⟩
  obtain ⟨d,a⟩ := VExact.exists (p:=p.val) e
  obtain ⟨b,hb⟩ := exists_nat_gt (-d)
  exact ⟨b,a.bound.mono (by linarith)⟩

private theorem jet_sum {ι : Type} (y : ι → PadicAlgCl p.val) (l : ℝ) (hl : 0 ≤ l)
    (hy : ∀ i, Taylor J (y i) 0 0 l) (s : Finset ι) :
    Taylor J (∑ i ∈ s, y i) 0 0 l := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨hl,VBound.zero,by rw [J.D_zero,sub_zero]; exact VBound.zero⟩
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    simpa only [zero_add] using (hy i).add ih

private theorem integral_bound (σ : K →+* PadicAlgCl p.val) (J : Jet p.val) :
    ∃ M : ℕ, ∀ x : 𝓞 K, Taylor J (σ x) 0 0 (M:ℝ) := by
  classical
  let b := RingOfIntegers.basis K
  choose B v using fun i => exists_order p (J.D (σ (b i)))
  let M := Finset.univ.sup B
  have hM : 0 ≤ (M:ℝ) := by positivity
  have a (i) : Taylor J (σ (b i)) 0 0 (M:ℝ) := by
    refine ⟨hM,ring_int σ _,?_⟩
    rw [sub_zero,zero_sub]
    have z : B i ≤ M := Finset.le_sup (Finset.mem_univ _)
    exact (v i).mono (neg_le_neg (by exact_mod_cast z))
  have c (n : ℤ) : Taylor J (n:PadicAlgCl p.val) 0 0 (M:ℝ) := by
    refine ⟨hM,(JBound.intCast n).val,?_⟩
    rw [sub_zero]
    exact ((JBound.intCast n).der J).mono (by linarith)
  refine ⟨M,fun x => ?_⟩
  rw [← b.sum_repr x, RingOfIntegers.coe_eq_algebraMap,map_sum,map_sum]
  apply jet_sum _ _ hM
  intro i
  rw [map_zsmul,map_zsmul,zsmul_eq_mul]
  simpa only [RingOfIntegers.coe_eq_algebraMap,mul_zero,zero_add] using
    (c (b.repr x i)).mul (a i)

theorem bounded (σ : K →+* PadicAlgCl p.val) (J : Jet p.val) :
    ∃ M, Bounded σ J M := by
  obtain ⟨M,h⟩ := integral_bound σ J
  refine ⟨M,fun x hx => ?_⟩
  obtain ⟨a,b,v,e⟩ := fraction hx
  have ha := (h a).err
  have hb := (h b).err
  rw [sub_zero,zero_sub] at ha hb
  have r := J.mul_err hx v.bound
  rw [← map_mul,e,zero_add] at r
  apply v.coe.cancel_left
  apply (((ha.sub ((hx.coe.mul hb).mono (by linarith))).sub
    (r.mono (by linarith : -(M:ℝ) ≤ 0))).mono (by linarith)).congr
  ring

omit [NumberField K] in
theorem Bounded.deep (h : Bounded σ J M) {x : K} (hx : VBound p.val (σ x) (M:ℝ)) :
    VBound p.val (J.D (σ x)) 0 := by
  let y := x/(p.val:K)^M
  have ht : VExact p.val ((p.val:PadicAlgCl p.val)^M) (M:ℝ) := by
    simpa only [mul_one] using VExact.self (p:=p.val) |>.pow M
  have hy : VBound p.val (σ y) 0 := by
    apply ht.cancel_left
    rw [add_zero]
    unfold y
    rw [map_div₀,map_pow,map_natCast,mul_div_cancel₀ _ ht.ne]
    exact hx
  have b := h y hy
  have v := ((JBound.natCast (p:=p.val) (p.val^M)).der J)
  rw [Nat.cast_pow] at v
  have u := J.mul_err ht.bound hy
  rw [show (p.val:PadicAlgCl p.val)^M*σ y=σ x by
    unfold y; rw [map_div₀,map_pow,map_natCast,mul_div_cancel₀ _ ht.ne]] at u
  apply (((u.mono (by positivity : 0 ≤ (M:ℝ)+0)).add
    ((ht.coe.bound.mul b).mono (by linarith))).add ((hy.coe.mul v).mono (by linarith))).congr
  ring

end LocalJet
