/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Mordell.Power
public import Campana.Quarter.Height
public import OrderBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Two factorizations of a difference of odd squares at a pure power of two. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Campana
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {x y m : ℕ}

private theorem diff_ordered (ox : ¬2 ∣ x) (oy : ¬2 ∣ y)
    (e : x^2=y^2+2^m) : x=y+2 ∧ 2*(x+y)=2^m := by
  have pos : 0 < 2^m := by positivity
  have l : y < x := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have f : (x-y)*(x+y)=2^m := by
    rw [Nat.sub_mul,show x*(x+y)=y*(x+y)+2^m by nlinarith]
    omega
  obtain ⟨i,hi,bi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show (x-y) ∣ 2^m by exact ⟨x+y,f.symm⟩)
  obtain ⟨j,hj,bj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show (x+y) ∣ 2^m by rw [← f]; exact dvd_mul_left _ _)
  have lo : 2 ≤ j := by
    by_contra! h
    interval_cases j <;> norm_num at bj <;> omega
  have dy : 4 ∣ x+y := by rw [bj]; exact pow_dvd_pow 2 lo
  have sm : i < 2 := by
    by_contra! h
    have dx : 4 ∣ x-y := by rw [bi]; exact pow_dvd_pow 2 h
    omega
  have d : x-y=2 := by interval_cases i <;> norm_num at bi <;> omega
  rw [d] at f
  exact ⟨by omega,f⟩

private theorem residue_four (h : ¬ 2 ∣ x) : x^2%4=1 := by
  have o : Odd x := Nat.odd_iff.mpr (by omega)
  obtain ⟨u,rfl⟩ := o
  rw [show (2*u+1)^2=4*(u^2+u)+1 by ring]
  omega

private theorem dyadic_squares (ox : ¬2 ∣ x) (oy : ¬2 ∣ y) (m4 : 4 ≤ m)
    (e : x^2+y^2=2^m ∨ x^2=y^2+2^m ∨ y^2=x^2+2^m) :
    x=2^(m-2)+1 ∨ x+1=2^(m-2) := by
  have f : 2^m=4*2^(m-2) := by
    rw [← show 2^2=4 by decide,← pow_add,Nat.add_sub_of_le (by omega : 2 ≤ m)]
  rcases e with e|e|e
  · have := residue_four ox
    have := residue_four oy
    omega
  · obtain ⟨a,b⟩ := diff_ordered ox oy e
    omega
  · obtain ⟨a,b⟩ := diff_ordered oy ox e
    omega

theorem dyadic_quartic (ox : ¬2 ∣ x) (oy : ¬2 ∣ y) (large : 6 ≤ m)
    (e : x^4+y^2=2^m ∨ x^4=y^2+2^m ∨ y^2=x^4+2^m) : False := by
  rw [show x^4=(x^2)^2 by ring] at e
  have h := dyadic_squares (x:=x^2) (fun d => ox (Nat.prime_two.dvd_of_dvd_pow d))
    oy (by omega) e
  have w : 1^2+x^2=2^(m-2) ∨ 1^2=x^2+2^(m-2) ∨ x^2=1^2+2^(m-2) := by
    norm_num
    omega
  have v := dyadic_squares (by decide : ¬2 ∣ 1) ox (by omega) w
  have t := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ m-2-2 by omega)
  omega

theorem dyadic_signed {X Y Z : ℤ} (s : Data X Y Z) (h : IsCoprime X Y)
    (cx : X.natAbs=x^4) (cy : Y.natAbs=y^2)
    (large : 6 ≤ m) (e : Z.natAbs=2^m) : False := by
  have even : 2 ∣ Z.natAbs := by rw [e]; exact dvd_pow_self 2 (by omega)
  have z := s.sum
  have ox : ¬ 2 ∣ x := by
    intro d
    have x2 : 2 ∣ X.natAbs := by rw [cx]; exact dvd_pow d (by decide)
    exact Mordell.cop_not h (by decide : 1 < 2) x2 (by omega)
  have oy : ¬ 2 ∣ y := by
    intro d
    have y2 : 2 ∣ Y.natAbs := by rw [cy]; exact dvd_pow d (by decide)
    exact Mordell.cop_not h (by decide : 1 < 2) (by omega) y2
  exact dyadic_quartic ox oy large (by omega)

end Campana
