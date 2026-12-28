/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Harmonic.Forms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! An exact Bézout identity pays for both the arithmetic content and the archimedean norm. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

def denom : ℕ := 2^11 * 3^21
abbrev Row := List (ℤ × ℤ)

def evalRow {K : Type*} [CommRing K] (w t : K) : Row → K
  | [] => 0
  | a::r => (a.1:K) + (a.2:K)*w + t*evalRow w t r

def mass : Row → ℕ
  | [] => 0
  | a::r => a.1.natAbs + 2*a.2.natAbs + mass r

def left : Row :=
  [(0,16582513964),(96142444376,0),(0,-83672079227),
   (-6133541776,0),(0,1271615839),(9400950584,0),
   (0,84333933616),(-97649648896,0),(0,-20173765184),
   (2875535872,0)]

def right : Row :=
  [(0,25258898848),(-151281776896,0),(0,-129949424672),
   (105467197136,0),(0,295073604469),(80385891944,0),
   (0,-215455120448),(-50319195136,0),(0,46008573952)]

theorem total : mass left + mass right ≤ denom := by decide +kernel

set_option maxHeartbeats 6400000 in
theorem bezout {K : Type*} [CommRing K] {w : K} (hw : w^2 = -2) (t : K) :
    evalRow w t left * A w t + evalRow w t right * C w t = (denom:K) := by
  simp only [A,C,F,H,left,right,evalRow,denom]
  push_cast
  ring_nf
  simp only [show w^6 = -8 by rw [pow_succ,fifth hw,mul_assoc,← sq,hw]; ring,
    fifth hw,fourth hw,cube hw,hw]
  ring

theorem norm_int (u : ℤ) : ‖(u:ℂ)‖ = (u.natAbs:ℝ) := by
  rw [Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem row_bound (r : Row) {w t : ℂ} (hw : ‖w‖ ≤ 2) (ht : ‖t‖ ≤ 1) :
    ‖evalRow w t r‖ ≤ (mass r:ℝ) := by
  induction r with
  | nil => simp [evalRow,mass]
  | cons a r ih =>
    rw [evalRow,mass,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    apply (norm_add_le ..).trans
    rw [norm_mul]
    refine add_le_add ((norm_add_le ..).trans ?_)
      ((mul_le_of_le_one_left (norm_nonneg _) ht).trans ih)
    rw [norm_mul,norm_int,norm_int,mul_comm _ (‖w‖)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hw (by positivity))

theorem row_integral (r : Row) {p : Nat.Primes} {w t : PadicAlgCl p.val}
    (hw : VBound p.val w 0) (ht : VBound p.val t 0) : VBound p.val (evalRow w t r) 0 := by
  induction r with
  | nil => exact VBound.zero
  | cons a r ih =>
    have u := (JBound.intCast a.2).val.mul hw
    have v := ht.mul ih
    rw [add_zero] at u v
    exact ((JBound.intCast a.1).val.add u).add v

end Harmonic
