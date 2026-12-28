/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The primitive generalized Fermat equation with arbitrary coefficients. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Campana
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {x y z A B C : ℤ} {a b c U : ℕ}

theorem powered (d : A.natAbs ∣ U) : FullAway U a (A*x^a).natAbs := by
  intro p hp h f
  rw [Int.natAbs_mul,Int.natAbs_pow] at f ⊢
  have v := (hp.dvd_mul.mp f).resolve_left (fun k => h (dvd_trans k d))
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow v) a) _

private theorem three_powers (h : (x.natAbs.gcd y.natAbs).Coprime z.natAbs) :
    ((x.natAbs^a).gcd (y.natAbs^b)).Coprime (z.natAbs^c) := by
  apply Nat.coprime_of_dvd
  intro p hp d t
  have u := hp.dvd_of_dvd_pow (dvd_trans d (Nat.gcd_dvd_left _ _))
  have v := hp.dvd_of_dvd_pow (dvd_trans d (Nat.gcd_dvd_right _ _))
  exact hp.not_dvd_one ((Nat.dvd_gcd (Nat.dvd_gcd u v) (hp.dvd_of_dvd_pow t)).trans
    (dvd_of_eq h))

private theorem common (dA : A.natAbs ∣ U) (dB : B.natAbs ∣ U) (dC : C.natAbs ∣ U)
    (eq : A*x^a + B*y^b = C*z^c) (h : (x.natAbs.gcd y.natAbs).Coprime z.natAbs) :
    (A*x^a).natAbs.gcd (B*y^b).natAbs ∣ U := by
  let d := (A*x^a).natAbs.gcd (B*y^b).natAbs
  have dx : d ∣ (A*x^a).natAbs := Nat.gcd_dvd_left ..
  have dy : d ∣ (B*y^b).natAbs := Nat.gcd_dvd_right ..
  have dz : d ∣ (C*z^c).natAbs := by
    rw [← eq,← Int.natCast_dvd]
    exact dvd_add (Int.natCast_dvd.mpr dx) (Int.natCast_dvd.mpr dy)
  rw [Int.natAbs_mul,Int.natAbs_pow] at dx dy dz
  have f := Nat.dvd_gcd (Nat.dvd_gcd
    (dx.trans (mul_dvd_mul_right dA _)) (dy.trans (mul_dvd_mul_right dB _)))
    (dz.trans (mul_dvd_mul_right dC _))
  rwa [Nat.gcd_mul_left,Nat.gcd_mul_left,(three_powers (a:=a) (b:=b) (c:=c) h).gcd_eq_one,
    Nat.mul_one] at f

def modulus (A B C : ℤ) := (A.natAbs.lcm B.natAbs).lcm C.natAbs

/-- Arbitrary nonzero coefficients. Only a common divisor of all three bases is excluded. -/
theorem twisted (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hyp : 1/(a:ℝ) + 1/(b:ℝ) + 1/(c:ℝ) < 1)
    (hx : A*x^a ≠ 0) (hy : B*y^b ≠ 0) (hz : C*z^c ≠ 0)
    (eq : A*x^a + B*y^b = C*z^c)
    (primitive : (x.natAbs.gcd y.natAbs).Coprime z.natAbs) :
    max (A*x^a).natAbs (max (B*y^b).natAbs (C*z^c).natAbs) <
      modulus A B C * (2^29221 * (supportProduct (modulus A B C))^360) := by
  have u : 0 < modulus A B C :=
    Nat.lcm_pos (Nat.lcm_pos (Int.natAbs_pos.mpr (left_ne_zero_of_mul hx))
      (Int.natAbs_pos.mpr (left_ne_zero_of_mul hy))) (Int.natAbs_pos.mpr (left_ne_zero_of_mul hz))
  have da : A.natAbs ∣ modulus A B C := (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)
  have db : B.natAbs ∣ modulus A B C := (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)
  have dc : C.natAbs ∣ modulus A B C := Nat.dvd_lcm_right _ _
  have g := common da db dc eq primitive
  exact (normalized ha hb hc hyp u hx hy hz eq g (powered da) (powered db) (powered dc)).trans_le
    (Nat.mul_le_mul_right _ (Nat.le_of_dvd u g))

end Campana
