/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import OrderBound.Ratio
public import OrderBound.Flags
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The rational quartic coefficient and its companion. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace OrderBound
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {K : Type*} [Field K] {X Y Z : ℤ} {p : Nat.Primes}

def branch (K : Type*) [Field K] (W Z : ℤ) := (2:K)^4 * ((W:K)/Z)

theorem Problem.branches [CharZero K] (s : Problem X Y Z) :
    branch K X Z + branch K Y Z = 16 := by
  have z : (Z:K) ≠ 0 := by exact_mod_cast s.hz
  have h : (X:K) + Y = Z := by exact_mod_cast s.sum
  unfold branch
  field_simp
  linear_combination 16*h

theorem Problem.ne [CharZero K] (s : Problem X Y Z) : branch K X Z ≠ 0 := by
  have x : (X:K) ≠ 0 := by exact_mod_cast s.hx
  have z : (Z:K) ≠ 0 := by exact_mod_cast s.hz
  exact mul_ne_zero (by norm_num) (div_ne_zero x z)

theorem branch_map {L : Type*} [Field L] (σ : K →+* L) (X Z : ℤ) :
    σ (branch K X Z) = branch L X Z := by
  simp only [branch,map_mul,map_pow,map_ofNat,map_div₀,map_intCast]

def baseVal (p : Nat.Primes) (W Z : ℤ) := 4*δ p + (ν p W-ν p Z)

theorem coeff_val (s : Problem X Y Z) (p : Nat.Primes) :
    VExact p.val (branch (PadicAlgCl p.val) X Z) (baseVal p X Z) := by
  have b := ((two p).pow 4).mul ((exact_int p s.hx).val.div (exact_int p s.hz).val)
  simpa only [baseVal,branch,Nat.cast_ofNat] using b

theorem branch_rule (s : Problem X Y Z) (p : Nat.Primes) :
    ∃ l : ℝ, Rule p 0 (baseVal p X Z) l ∧
      JExact (branch (PadicAlgCl p.val) X Z) (baseVal p X Z) (baseVal p X Z-l) := by
  by_cases zero : δ p = 0 ∧ baseVal p X Z = 0
  · obtain ⟨hd,hx⟩ := zero
    have e : ν p X = 0 ∧ ν p Z = 0 := by
      unfold baseVal at hx
      rcases s.primitive p with a|a <;> constructor <;> linarith
    have v := JBound.natCast (p:=p.val) 2
    rw [Nat.cast_ofNat] at v
    have b := two p
    rw [hd] at b
    have w : JExact (2:PadicAlgCl p.val) 0 (0-0) := (v.exact b).mono (by norm_num)
    have j := (w.pow_loss 4).mul_loss
      ((Ratio.unit_jet s.hx e.1).div_loss (Ratio.unit_jet s.hz e.2))
    rw [hx]
    refine ⟨0,?_,?_⟩
    · constructor <;> intros <;> linarith
    · simpa only [branch,Nat.cast_ofNat,mul_zero,sub_zero,add_zero] using j
  have a := (marks p).1
  refine ⟨1,?_,?_⟩
  · constructor <;> intros <;> first | linarith | exact (zero ⟨by assumption,by assumption⟩).elim
  · have j := ((JExact.two_of (two p)).pow_loss 4).mul_loss
      ((exact_int p s.hx).div_loss (exact_int p s.hz))
    simpa only [Nat.cast_ofNat,branch,baseVal] using j

/-- At the denominator primes the two valuation slopes are -1 and 1/3.
    This rescaling keeps the infinite-place norms of the two groups close. -/
def shade (c : ℝ) : ℝ := min (5/36*c) (-(19/36)*c)

def cap (Z : ℤ) (p : Nat.Primes) : ℝ := 5/36*(4*δ p-ν p Z)

def feeTwo (Z : ℤ) : ℝ := if 2 ∣ Z.natAbs then -(8/3:ℝ) else 4.4

def localSum (X Y Z : ℤ) (p : Nat.Primes) : ℝ :=
  0.54982*ν p X + 0.25070*ν p Y + 0.09*(rem3 p X + rem3 p Y) -
    2/3*ν p Z - feeTwo Z*δ p - (67/12)*γ p

theorem val_two_ne (h : Z ≠ 0) (hp : δ p = 1) : 2 ∣ Z.natAbs ↔ ν p Z ≠ 0 := by
  have e : p.val = 2 := by simpa [δ] using hp
  rw [← pow_one 2,Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr h)]
  unfold ν
  rw [e]
  norm_cast
  omega

end OrderBound
