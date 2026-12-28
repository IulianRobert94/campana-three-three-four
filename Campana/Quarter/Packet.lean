/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Quarter.Branches
public import Campana.Quarter.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Include negative caps from the poles in a four-point spectral packet. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Quarter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

def gain (X Z : ℤ) (rate d : ℝ) (p : Nat.Primes) : ℝ :=
  rate/4*ν p X-ν p Z/4-d/4*δ p

def cap (Z : ℤ) (p : Nat.Primes) : ℝ := -ν p Z/4

structure Fine (X Y Z : ℤ) (rate d : ℝ) : Prop extends Limits.Deep X Y Z where
  fourth (p : Nat.Primes) : ν p X = 0 ∨ Tier rate (ν p X)
  fee : 6 ≤ d
  odd (p : Nat.Primes) : ν p Z = 0 → 10.7*δ p ≤ d*δ p

variable {X Y Z : ℤ} {p : Nat.Primes} {u t r : PadicAlgCl p.val} {c m k d a rate : ℝ}

private theorem nonpos (t : PadicAlgCl p.val) :
    square.padMin t 1 ≤ 0 := by
  have v : VExact p.val (1 : PadicAlgCl p.val) 0 := VExact.one
  simp [padMin,v.padVal,Shape.n]

theorem local_gain (s : Data X Y Z) (o : Fine X Y Z rate d) (f : RootsOf X Z t r) :
    ∃ a b, paid p t a ∧ paid p r b ∧ 4*gain X Z rate d p ≤ a+b ∧
      square.padMin t 1 ≤ cap Z p ∧ square.padMin (-t) 1 ≤ cap Z p ∧
      square.padMin r 1 ≤ cap Z p ∧ square.padMin (-r) 1 ≤ cap Z p := by
  have h := f.enter s
  have ht : t^2=(1-(1-2*t^2))/2 := by ring
  have hr : r^2=(1+(1-2*t^2))/2 := by linear_combination f.add
  have hp := (marks p).1
  rcases o.high p with hz|hz
  · have a := o.odd p hz
    have low : cap Z p = 0 := by simp [cap,hz]
    rw [low]
    rcases o.fourth p with hx|hx
    · have b := unit s h o.toDeep ht hz hx
      rw [← sub_neg_eq_add] at hr
      have c := unit s h.flip o.toDeep hr hz hx
      exact ⟨_,_,b,c,by rw [gain,hx,hz]; linarith,
        nonpos _,nonpos _,nonpos _,nonpos _⟩
    · obtain ⟨_,_,l,m,n⟩ := zero s h ht hr hz hx
      exact ⟨_,_,l,m,by rw [gain,hz]; linarith,
        nonpos _,nonpos _,nonpos _,nonpos _⟩
  · have hx := (s.primitive p).resolve_right (by linarith)
    obtain ⟨a,b,c⟩ := pole s h ht hz
    rw [← sub_neg_eq_add] at hr
    obtain ⟨a',b',c'⟩ := pole s h.flip hr hz
    exact ⟨_,_,a,a',by rw [gain,hx]; linarith [mul_le_mul_of_nonneg_right o.fee hp],b,c,b',c'⟩

theorem packet {u v : Qbar} (s : Data X Y Z) (o : Fine X Y Z rate d) (f : RootsOf X Z u v)
    (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) :
    ∃ l : Idx → ℝ, (∀ i, square.Local p level (σ (orientPair u v i) / σ 1) (l i) ∧
      square.padMin (σ (orientPair u v i)) (σ 1) ≤ cap Z p) ∧
      (Fintype.card Idx : ℝ) * gain X Z rate d p ≤
        ∑ i, (l i + square.padMin (σ (orientPair u v i)) (σ 1)) := by
  obtain ⟨a,b,⟨j,k,y,z,L⟩,⟨l,m,r,t,M⟩,N,b₁,b₂,b₃,b₄⟩ := local_gain s o (f.map σ)
  let v₀ (i : Idx) := if i.1 then (if i.2 then j else k) else (if i.2 then l else m)
  simp only [map_one,div_one]
  refine ⟨v₀,fun i => ?_,?_⟩
  · rcases i with ⟨i₁,i₂⟩
    cases i₁ <;> cases i₂ <;> simp only [orientPair,v₀,Bool.false_eq_true,↓reduceIte,map_neg] <;>
      exact ⟨by assumption,by assumption⟩
  · rw [Fintype.sum_prod_type]
    simp [Idx,orientPair,v₀]
    linarith only [L,M,N]

end Quarter
