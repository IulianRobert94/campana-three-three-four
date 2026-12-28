/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Removing a common factor with no dependence on its large prime powers. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Campana
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {a b c U d : ℕ} {X Y Z : ℤ}

def supportProduct (U : ℕ) := ∏ p ∈ U.primeFactors, p

theorem support_pos (u : 0 < U) : 0 < supportProduct U :=
  Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd U) u

theorem FullAway.strip {m n : ℕ} (f : FullAway U a m) (u : 0 < U) (l : d ∣ U)
    (e : m = d * n) : FullAway (supportProduct U) a n := by
  intro p hp hx hd
  have ht : ¬ p ∣ U := fun h => hx
    (Finset.dvd_prod_of_mem (fun i => i) (hp.mem_primeFactors h u.ne'))
  have pp := hp.coprime_iff_not_dvd.mpr (fun z => ht (dvd_trans z l))
  rw [e] at f
  exact (pp.pow_left a).dvd_of_dvd_mul_left
    (f p hp ht (dvd_mul_of_dvd_right hd _))

/-- The weighted entries may have a common divisor. Both it and the exceptional
primes are covered by U. Only its distinct primes enter the exponent 360. -/
theorem normalized (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hyp : 1/(a:ℝ) + 1/(b:ℝ) + 1/(c:ℝ) < 1)
    (u : 0 < U) (hx : X≠0) (hy : Y≠0) (hz : Z≠0) (sum : X+Y=Z)
    (hd : X.natAbs.gcd Y.natAbs ∣ U)
    (fx : FullAway U a X.natAbs) (fy : FullAway U b Y.natAbs) (fz : FullAway U c Z.natAbs) :
    max X.natAbs (max Y.natAbs Z.natAbs) <
      X.natAbs.gcd Y.natAbs * (2^29221 * (supportProduct U)^360) := by
  let g := X.natAbs.gcd Y.natAbs
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hx)
  obtain ⟨x,xe⟩ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left X.natAbs Y.natAbs)
  obtain ⟨y,ye⟩ := Int.natCast_dvd.mpr (Nat.gcd_dvd_right X.natAbs Y.natAbs)
  change X = (g:ℤ)*x at xe
  change Y = (g:ℤ)*y at ye
  have ze : Z = (g:ℤ)*(x+y) := by rw [← sum,xe,ye,mul_add]
  have px : x ≠ 0 := right_ne_zero_of_mul (xe ▸ hx : (g:ℤ)*x ≠ 0)
  have py : y ≠ 0 := right_ne_zero_of_mul (ye ▸ hy : (g:ℤ)*y ≠ 0)
  have pz : x+y ≠ 0 := right_ne_zero_of_mul (ze ▸ hz : (g:ℤ)*(x+y) ≠ 0)
  have ax : X.natAbs = g*x.natAbs := by rw [xe,Int.natAbs_mul,Int.natAbs_natCast]
  have ay : Y.natAbs = g*y.natAbs := by rw [ye,Int.natAbs_mul,Int.natAbs_natCast]
  have az : Z.natAbs = g*(x+y).natAbs := by rw [ze,Int.natAbs_mul,Int.natAbs_natCast]
  have cp : x.natAbs.Coprime y.natAbs := by
    have e : X.natAbs.gcd Y.natAbs = g := rfl
    rw [ax,ay,Nat.gcd_mul_left] at e
    exact Nat.eq_of_mul_eq_mul_left hg (e.trans (Nat.mul_one g).symm)
  have ed : g ∣ U := hd
  have k := Atlas.outside (support_pos u) ha hb hc hyp px py pz rfl cp
    (fx.strip u ed ax) (fy.strip u ed ay) (fz.strip u ed az)
  change _ < g * _
  rw [ax,ay,az,Nat.mul_max_mul_left,Nat.mul_max_mul_left]
  exact Nat.mul_lt_mul_of_pos_left k hg

end Campana
