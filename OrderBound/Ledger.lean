/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import OrderBound.Place
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Vieta's formulas make the sum of the four local bounds explicit. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace OrderBound
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {p : Nat.Primes} {X Y Z : ℤ}

private theorem claim_total (s : Problem X Y Z) (c b e : Fin 4 → ℝ)
    (hc : ∑ i, c i = 3*γ p) (hb : ∑ i, b i = baseVal p X Z)
    (he : ∑ i, e i = baseVal p Y Z) :
    localSum X Y Z p ≤ ∑ i, claim X Y Z p (c i) (b i) (e i) := by
  by_cases hz : ν p Z = 0
  · simp only [claim,hz,↓reduceIte,Middle.target,Bool.not_true,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,hc,hb,he]
    rw [baseVal,baseVal,localSum,hz,sub_zero,sub_zero]
    rcases delta_cases p with hp|hp
    · simp only [hp,mul_zero,zero_add,sub_zero]
      rw [weight_eq true hp,weight_eq false hp]
      norm_num [rate]
      linarith
    have d := (val_two_ne s.hz hp).not.mpr (not_not.mpr hz)
    rw [weight_two true hp,weight_two false hp,feeTwo,ite_eq_right d,hp]
    norm_num [rate]
    linarith only [rem_max (W:=X) (p:=p),rem_max (W:=Y) (p:=p)]
  · simp only [claim,hz,↓reduceIte,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat,hc,hb]
    obtain ⟨x,y⟩ := s.zunit p hz
    rw [baseVal,localSum,x,y,rem_zero x,rem_zero y]
    rcases delta_cases p with hp|hp
    · rw [hp]
      linarith [(marks p).2.1]
    have d := (val_two_ne s.hz hp).mpr hz
    rw [feeTwo,ite_eq_left d]
    linarith [(marks p).2.1]

private theorem val_sum {u : Fin 4 → PadicAlgCl p.val} {t : ℝ}
    (h : VExact p.val (∏ i, u i) t) : ∑ i, padVal (u i) = t := by
  have v (i : Fin 4) : VExact p.val (u i) (padVal (u i)) :=
    vExact_padVal (Finset.prod_ne_zero_iff.mp h.ne i (Finset.mem_univ _))
  rw [Fin.prod_univ_four] at h
  rw [Fin.sum_univ_four]
  exact ((((v 0).mul (v 1)).mul (v 2)).mul (v 3)).unique h


variable {r : Fin 4 → Qbar} {a : Fin 4 → Qbar}

theorem places (s : Problem X Y Z) (f : Four (branch Qbar X Z) r)
    (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) :
    (∑ i, padVal (σ (r i))) = 3*γ p ∧
    (∑ i, padVal (σ (r i)-1)) = baseVal p X Z ∧
    (∑ i, padVal (σ (r i)+1)) = baseVal p Y Z := by
  obtain ⟨v,b,e⟩ := f.products s.branches
  have mv := congrArg σ v
  have mb := congrArg σ b
  have me := congrArg σ e
  simp only [map_prod,map_add,map_sub,map_neg,map_one,map_ofNat,map_pow,branch_map] at mv mb me
  refine ⟨val_sum ?_,val_sum ?_,val_sum ?_⟩
  · rw [mv]
    simpa only [Nat.cast_ofNat] using ((three p).pow 3).neg
  · rw [mb]
    exact (coeff_val s p).neg
  · rw [me]
    exact (coeff_val s.swap p).neg

private theorem scale_val {x z : PadicAlgCl p.val} (hp : x^24 = z^5)
    (hz : z ≠ 0) : hex.padMin x (x/z) = shade (padVal z) := by
  have hk := vExact_padVal hz
  have v : VExact p.val (x^24) (5*padVal z) := by
    rw [hp]
    simpa only [Nat.cast_ofNat] using hk.pow 5
  have u := v.of_pow (by decide : 24 ≠ 0)
  rw [padMin,u.padVal,(u.div hk).padVal,shade]
  norm_num [n]
  simp only [min_def]
  split_ifs <;> linarith

theorem scale_ratio {K : Type*} [Field K] {x z : K} (hp : x^24 = z^5) (hz : z ≠ 0) :
    x / (x/z) = z := by
  have hx : x ≠ 0 := fun e => (pow_ne_zero 5 hz)
    (by rw [←hp,e,zero_pow (by decide)])
  exact div_div_cancel₀ hx

theorem packet (s : Problem X Y Z) (f : Four (branch Qbar X Z) r)
    (ha : ∀ i, a i^24 = r i^5) (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) :
    ∃ d : Fin 4 → ℝ, (∀ i, hex.Local p q (σ (a i) / σ (a i/r i)) (d i) ∧
        hex.padMin (σ (a i)) (σ (a i/r i)) ≤ cap Z p) ∧
      (Fintype.card (Fin 4) : ℝ) * (localSum X Y Z p / 4) ≤
        ∑ i, (d i + hex.padMin (σ (a i)) (σ (a i/r i))) := by
  let c i := padVal (σ (r i))
  let b i := padVal (σ (r i)-1)
  let e i := padVal (σ (r i)+1)
  let g i := claim X Y Z p (c i) (b i) (e i)
  have pv i : hex.padMin (σ (a i)) (σ (a i/r i)) = shade (c i) := by
    rw [map_div₀]
    exact scale_val (by rw [← map_pow,ha,map_pow]) ((map_ne_zero σ).mpr (f.fiber i).nonzero)
  refine ⟨fun i => g i - shade (c i),?_,?_⟩
  · intro i
    have w := (f.fiber i).map σ
    rw [branch_map] at w
    have v := point s w
    rw [← map_div₀,scale_ratio (ha i) (f.fiber i).nonzero,pv]
    exact ⟨v.2,v.1⟩
  · obtain ⟨hc,hb,he⟩ := places s f p σ
    have g' : localSum X Y Z p ≤ ∑ i, g i := claim_total s c b e hc hb he
    simp only [pv,sub_add_cancel,Fintype.card_fin,Nat.cast_ofNat]
    linarith

end OrderBound
