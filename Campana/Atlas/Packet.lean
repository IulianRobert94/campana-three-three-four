/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Vieta
public import Campana.Atlas.Algebraic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The complete finite-place ledger over the fibre. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Real
open LocalJet (Mode)

def Mask (s : Spec) (R : ℕ) : Prop :=
  ∀ p : Nat.Primes, p.val ∣ s.D → LocalJet.budget (6*(2*s.n)) p ≤ ν p R

def expense (R U : ℕ) (p : Nat.Primes) : ℝ := ν p R + ν p U + 3.1*(δ p+γ p)

def pay (A : Mode) (s : Spec) (R U : ℕ) (p : Nat.Primes) (t : PadicAlgCl p.val) : ℝ :=
  A.reward t - expense R U p - A.scale*s.fee p/s.deg

def finiteGain (A : Mode) (s : Spec) (R U : ℕ) (X : ℤ) (p : Nat.Primes) : ℝ :=
  (A.rate*ν p X-(A.rate+A.scale)*s.fee p)/s.deg - expense R U p

theorem finite_sum (A : Mode) (s : Spec) (R U : ℕ) (X : ℤ) : HasPrimeSum (finiteGain A s R U X)
    ((A.rate*log X.natAbs-(A.rate+A.scale)*log s.D)/s.deg - (log R+log U+3.1*(log 2+log 3))) := by
  have b (n : ℕ) : HasPrimeSum (fun p => ν p n) (log n) := by
    have d := HasPrimeSum.factorization (n:ℤ).natAbs
    rw [Int.natAbs_natCast] at d
    exact d
  exact ((((HasPrimeSum.factorization X.natAbs).const_mul A.rate).sub
    ((b s.D).const_mul (A.rate+A.scale))).div_const s.deg).sub
      (((b R).add (b U)).add ((HasPrimeSum.two.add HasPrimeSum.three).const_mul 3.1))

variable {r : Cover} {X Y Z : ℤ} {w : Qbar} {t : Fin (2*r.s.n) → Qbar}
variable {b c : Fin (2*r.s.n) → Qbar} {R U : ℕ}

theorem packet {A : Mode} (fit : Suitable A r.s) (s : Data X Y Z) (mask : Mask r.s R)
    (reg : ∀ p, Orders r.s p X Y Z ∨ 1 ≤ ν p U) (f : Fibre r w (X:Qbar) Z t)
    (u : ∀ i, Point r.s r.front X Y Z w (t i) (c i)) (g : ∀ i, c i*(b i)^(2*r.s.n)=1)
    (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) :
    ∃ d : Fin (2*r.s.n) → ℝ, (∀ i, A.geo.Local p A.q (σ (t i*b i)/σ (b i)) (d i) ∧
        A.geo.padMin (σ (t i*b i)) (σ (b i)) ≤ 0) ∧
      (Fintype.card (Fin (2*r.s.n)) : ℝ)*finiteGain A r.s R U X p ≤
        ∑ i, (d i + A.geo.padMin (σ (t i*b i)) (σ (b i))) := by
  refine ⟨fun i => pay A r.s R U p (σ (t i))-A.geo.padMin (σ (t i*b i)) (σ (b i)),?_,?_⟩
  · intro i
    have ne := (map_ne_zero σ).mpr (scale_ne f.ok.shape (g i))
    have gg : σ (c i)*(σ (b i))^(2*r.s.n)=1 := by rw [← map_pow,← map_mul,g i,map_one]
    have pt := (u i).map σ
    obtain ⟨up,low,k⟩ := local_point (B:=σ (b i)) f.ok fit s (reg p) pt gg
    simp only [map_mul,mul_div_cancel_right₀ _ ne]
    refine ⟨?_,up⟩
    rw [neg_div] at low
    unfold pay expense
    by_cases h : p.val ∣ r.s.D
    · have a := pt.factors s
      have j := control f.ok s f.root (f.over i) σ
      have z := A.charge j (by unfold LocalJet.budget; simp) a.1 a.2.1 a.2.2.1
      exact z.mono (by linarith only [low,mask p h,nonneg p U])
    have hf : r.s.fee p = 0 := by
      simp only [Spec.fee,ν,Int.natAbs_natCast,Nat.factorization_eq_zero_of_not_dvd h,
        Nat.cast_zero]
    exact (k hf).mono (by linarith only [low,nonneg p R,(marks p).1,(marks p).2.1])
  · have x := contacts s f σ 1 (by norm_num)
    have y := contacts s f σ (-1) (by norm_num)
    simp only [Int.cast_one,Int.cast_neg,sub_neg_eq_add] at x y
    simp only [sub_add_cancel,pay,Mode.reward,finiteGain,Mode.rate,Finset.sum_sub_distrib,
      Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    rw [show ((2*r.s.n:ℕ):ℝ) = r.s.deg by rfl, mul_sub,
      mul_div_cancel₀ _ f.ok.shape.deg_pos.ne',mul_div_cancel₀ _ f.ok.shape.deg_pos.ne']
    have c := A.coeff
    linarith only [mul_le_mul_of_nonneg_left x (show 0 ≤ A.first by linarith),
      mul_le_mul_of_nonneg_left y c.1]

end Atlas
