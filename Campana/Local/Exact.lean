/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Local.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Uniform relative precision on a finite number field. Only the ramification index at the chosen embedding enters. -/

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

private theorem peel_integral (h : Bounded σ J M) (v : VExact p.val (σ z) (1/(ram σ:ℝ)))
    (r : ℕ) (hk : M*ram σ ≤ n+r) (b : VBound p.val (σ x) (level σ n)) :
    VBound p.val (J.D (σ x)) (-loss σ) := by
  have neg : -loss σ ≤ 0 := by linarith [loss_ge σ]
  induction r generalizing n x with
  | zero =>
    rw [add_zero] at hk
    exact (h.deep (b.mono (precision σ hk))).mono neg
  | succ r ih =>
    have e : M*ram σ ≤ n+1+r := by omega
    rcases advance b with g|g
    · exact ih e g
    obtain ⟨d,w,y,k⟩ := h.step v g
    have d0 := w.bound.mono (level_nn σ n)
    have r0 := y.mono (level_nn σ (n+1))
    have r1 := ih e y
    have a := (JBound.natCast (p:=p.val) (n%ram σ)).val.mul d0
    rw [zero_add] at a
    have b1 := a.coe.mul (slope_bound v J)
    rw [zero_add] at b1
    have b2 := k.err
    rw [sub_zero] at b2
    have b3 : VBound p.val (J.D (σ d)) (-loss σ) := by
      apply ((b2.mono neg).add b1).congr
      ring
    have b4 := J.add_err r0 d0
    rw [← map_add,sub_add_cancel] at b4
    apply (((b4.mono neg).add r1).add b3).congr
    ring

theorem integral_jet (hx : VBound p.val (σ x) 0) : JBound (σ x) 0 (-loss σ) := by
  refine ⟨hx,fun J => ?_⟩
  obtain ⟨M,h⟩ := bounded σ J
  obtain ⟨z,v⟩ := generator σ
  exact peel_integral h v (n:=0) (M*ram σ) (by omega) (by rw [level_zero]; exact hx)

theorem generator_jet (v : VExact p.val (σ z) (1/(ram σ:ℝ))) :
    JExact (σ z) (1/(ram σ:ℝ)) (1/(ram σ:ℝ)-loss σ) := by
  refine ⟨v,fun J => ?_⟩
  rw [sub_eq_add_neg]
  apply (v.coe.bound.mul (slope_bound v J)).congr
  unfold slope
  exact (mul_div_cancel₀ _ v.coe.ne).symm

private theorem positive_jet {m : ℝ} (v : VExact p.val (σ x) m) (hm : 0 ≤ m) :
    JExact (σ x) m (m-loss σ) := by
  obtain ⟨j,h⟩ := discrete (σ:=σ) ((map_ne_zero σ).mp v.ne)
  have he := v.unique h
  have j0 : 0 ≤ j := by
    have a : (0:ℝ) ≤ j := by
      have b : 0 ≤ (j:ℝ)/(ram σ:ℝ) := he ▸ hm
      rwa [le_div_iff₀ (ram_real σ),zero_mul] at b
    exact_mod_cast a
  obtain ⟨π,vπ⟩ := generator σ
  have q := (generator_jet vπ).pow_loss j.toNat
  have e : (j.toNat:ℝ)*(1/(ram σ:ℝ))=m := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg j0,he]
    ring
  rw [e] at q
  have vx := v.div q.val
  rw [sub_self,← map_pow,← map_div₀] at vx
  have u : JExact (σ (x/π^j.toNat)) 0 (0-loss σ) := by
    rw [zero_sub]; exact (integral_jet vx.bound).exact vx
  have r := u.mul_loss q
  rw [map_div₀,map_pow,div_mul_cancel₀ _ q.val.ne,zero_add] at r
  exact r

theorem relative {m : ℝ} (v : VExact p.val (σ x) m) :
    JExact (σ x) m (m-loss σ) := by
  rcases le_total 0 m with h|h
  · exact positive_jet v h
  have e := v.inv
  rw [← map_inv₀] at e
  have r := (positive_jet e (by linarith)).inv_loss
  rwa [map_inv₀,inv_inv,neg_neg] at r

end LocalJet
