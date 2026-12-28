/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import OrderBound.Region
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Two short odd witnesses can exclude an entire region of a cubic equation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace OrderBound
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

/-- The sum and difference equations are both dealt with by a single modulus. -/
def modulus : ℕ := 2^145
variable {x y u v a b : ℕ}

theorem cancellable (h : Odd x) : modulus.Coprime x :=
  (Nat.coprime_two_left.mpr h).pow_left _

theorem cube_eq (hx : Odd x) (hy : Odd y)
    (h : x^3 ≡ y^3 [MOD modulus]) : x ≡ y [MOD modulus] := by
  let f := x^2+x*y+y^2
  have hf : Odd f := by
    have ax : Odd (x^2) := hx.pow
    have ay : Odd (y^2) := hy.pow
    have m := hx.mul hy
    rw [Nat.odd_iff] at ax ay m ⊢
    unfold f
    rw [Nat.add_mod,Nat.add_mod (x^2),ax,m,ay]
  apply Nat.ModEq.cancel_right_of_coprime (cancellable hf)
  apply Nat.ModEq.add_left_cancel' (x^2*y+x*y^2)
  have z := h.add_right (2*(x^2*y+x*y^2))
  convert z using 1 <;> unfold f <;> ring

theorem cube_sum (hx : Odd x) (hy : Odd y)
    (h : modulus ∣ x^3+y^3) : modulus ∣ x+y := by
  let f := x^2+y^2-x*y
  have e : f+x*y = x^2+y^2 := Nat.sub_add_cancel (by nlinarith [sq_nonneg ((x:ℤ)-y)])
  have hf : Odd f := by
    have ax : Odd (x^2) := hx.pow
    have ay : Odd (y^2) := hy.pow
    have m := hx.mul hy
    have t := congrArg (· % 2) e
    rw [Nat.odd_iff] at ax ay m ⊢
    rw [Nat.add_mod,Nat.add_mod (x^2),m,ax,ay] at t
    omega
  apply (cancellable hf).dvd_of_dvd_mul_right
  have r : (x+y)*f = x^3+y^3 := by
    apply Nat.add_right_cancel (m:= (x+y)*(x*y))
    rw [← mul_add,e]
    ring
  rwa [r]

def good (a b u v : ℕ) : Prop :=
  u%2 = 1 ∧ v%2 = 1 ∧ u+v < 2^90 ∧
    (a*u^3 = b*v^3 ∨ (a*u^3+b*v^3)%modulus = 0)

instance good_decidable (a b u v : ℕ) : Decidable (good a b u v) := by
  unfold good
  infer_instance

theorem good.sound (h : good a b u v) (ha : Odd a)
    (hx : Odd x) (hy : Odd y) (bx : x < 2^55) (byy : y < 2^55)
    (cong : a*x^3 ≡ b*y^3 [MOD modulus]) : a*x^3 = b*y^3 := by
  obtain ⟨uo,vo,small,d⟩ := h
  have hu := Nat.odd_iff.mpr uo
  have hv := Nat.odd_iff.mpr vo
  have hs : x*v + y*u < modulus := by
    calc
      _ ≤ 2^55*v+2^55*u :=
        Nat.add_le_add (Nat.mul_le_mul_right _ bx.le) (Nat.mul_le_mul_right _ byy.le)
      _ = 2^55*(u+v) := by ring
      _ < 2^55*2^90 := Nat.mul_lt_mul_of_pos_left small (by decide)
      _ = modulus := by decide
  have m : a*(x*v)^3 ≡ b*v^3*y^3 [MOD modulus] := by
    convert cong.mul_right (v^3) using 1 <;> ring
  rcases d with d|d
  · rw [← d,mul_assoc a,← mul_pow,mul_comm u y] at m
    have eq := cube_eq (hx.mul hv) (hy.mul hu)
      (Nat.ModEq.cancel_left_of_coprime (cancellable ha) m)
    have z := eq.eq_of_lt_of_lt (by omega) (by omega)
    have pv : 0 < v := by omega
    apply Nat.mul_right_cancel (show 0 < v^3 by positivity)
    calc
      _ = a*(x*v)^3 := by ring
      _ = b*y^3*v^3 := by rw [z,mul_pow,← mul_assoc,mul_right_comm a,d]; ring
  · have c := (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_iff_mod_eq_zero.mpr d)).mul_right (y^3)
    rw [add_mul,zero_mul] at c
    have r := (m.add_left (a*u^3*y^3)).trans c
    have v₀ : a*((x*v)^3+(y*u)^3) ≡ a*0 [MOD modulus] := by
      convert r using 1
      ring
    have t := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.cancel_left_of_coprime (cancellable ha) v₀)
    have z := cube_sum (hx.mul hv) (hy.mul hu) t
    have hp : 0 < x*v + y*u := by
      have xx := Nat.odd_iff.mp hx
      have px : 0 < x := by omega
      have pv : 0 < v := by omega
      positivity
    exact (hs.not_ge (Nat.le_of_dvd hp z)).elim

end OrderBound
