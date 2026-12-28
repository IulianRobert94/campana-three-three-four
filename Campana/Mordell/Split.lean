/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Mordell.Large
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The split quadratic case, including the common factor 2. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 550
set_option maxRecDepth 8192
namespace Mordell
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {x y T a b : ℤ}

variable {p k : ℕ} {r s : ℤ}

private theorem moduli (c : IsCoprime r s) (q : 1 < p) :
    (r:ZMod p) ≠ 0 ∨ (s:ZMod p) ≠ 0 := by
  by_contra! h
  exact cop_not c q (vanish.mp h.1) (vanish.mp h.2)

private theorem cube_bound (h : |r^3| < 2^258) : |r| < 2^86 := by
  apply lt_of_pow_lt_pow_left₀ (n:=3) (by positivity)
  rw [← abs_pow]
  exact h

private theorem differ (cp : IsCoprime r s) (e : 2*r^3+s^3=T)
    (hr : |r| < 2^86) (hs : |s| < 2^86)
    (lo : 72 ≤ k) (t : T=(p:ℤ)^k) (pr : p=3 ∨ p=5 ∨ p=7) : False := by
  rcases pr with rfl|rfl|rfl
  · have g : 9 ∣ 2*r^3+s^3 := by
      rw [e,t]
      exact pow_dvd_pow (3:ℤ) (by omega : 2 ≤ k)
    have v : (((2*r^3+s^3:ℤ)):ZMod 9)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr g
    push_cast at v
    have tab : ∀ i j : ZMod 9, 2*i^3+j^3=0 → 3*i=0 ∧ 3*j=0 := by decide +kernel
    obtain ⟨i,j⟩ := tab _ _ v
    exact cop_not cp (by decide : 1 < 3) (nine i) (nine j)
  · apply p5_sum2 (k:=k) _ (moduli cp (by decide))
    refine ⟨by decide,lo,by decide,hr,hs,?_⟩
    rw [t] at e
    unfold Form.value
    linear_combination e
  · apply p7_sum2 (k:=k) _ (moduli cp (by decide))
    refine ⟨by decide,lo,by decide,hr,hs,?_⟩
    rw [t] at e
    unfold Form.value
    linear_combination e

private theorem half (h : IsCoprime a b) (e : a*b = 2*y^3)
    (d : 2 ∣ a) (g : a+b=T) (sa : |a| < 2^258) (sb : |b| < 2^258)
    (lo : 72 ≤ k) (t : T=(p:ℤ)^k) (pr : p=3 ∨ p=5 ∨ p=7) : False := by
  obtain ⟨u,rfl⟩ := d
  have sm : u*b=y^3 := by linarith
  have cp := h.of_mul_left_right
  obtain ⟨⟨r,rfl⟩,⟨s,rfl⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd cp (by decide : Odd 3) sm
  have cop := (cp.of_isCoprime_of_dvd_left (dvd_pow_self r (by decide : 3 ≠ 0))).of_isCoprime_of_dvd_right
    (dvd_pow_self s (by decide : 3 ≠ 0))
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<2)] at sa
  exact differ cop g (cube_bound (by linarith [abs_nonneg (r^3)])) (cube_bound sb) lo t pr

private theorem split_even (h : IsCoprime a T) (sum : a+b=2*T)
    (e : a*b=y^3) (d : 2 ∣ a)
    (sa : |a| < 2^258) (sb : |b| < 2^258)
    (lo : 72 ≤ k) (t : T=(p:ℤ)^k) (pr : p=2 ∨ p=3 ∨ p=5 ∨ p=7) : False := by
  have pr' := pr.resolve_left (by
    rintro rfl
    have z : (2:ℤ) ∣ T := by rw [t]; exact dvd_pow_self 2 (by omega)
    exact cop_not h (by decide : 1 < 2) (divide.mpr d) (divide.mpr z))
  obtain ⟨r,rfl⟩ := d
  obtain ⟨s,rfl⟩ : 2 ∣ b := by omega
  have eq : r+s=T := by omega
  have cp : IsCoprime r s := by
    have q := h.of_mul_left_right.add_mul_right_right (-1)
    rwa [show T+ -1*r = s by linarith] at q
  have d₂ : 2 ∣ (y^3).natAbs :=
    divide.mpr (by rw [← e]; exact dvd_mul_of_dvd_left (dvd_mul_right 2 r) _)
  rw [Int.natAbs_pow] at d₂
  obtain ⟨z,rfl⟩ : 2 ∣ y := divide.mp (Nat.prime_two.dvd_of_dvd_pow d₂)
  have f : r*s=2*z^3 := by linarith
  have q : 2 ∣ (r*s).natAbs := divide.mpr (by rw [f]; exact dvd_mul_right _ _)
  rw [Int.natAbs_mul] at q
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<2)] at sa sb
  rcases Nat.prime_two.dvd_mul.mp q with t|t
  · exact half cp f (divide.mp t) eq (by omega) (by omega) lo (p:=p) (by assumption) pr'
  · exact half cp.symm ((mul_comm s r).trans f) (divide.mp t) ((add_comm s r).trans eq)
      (by omega) (by omega) lo (p:=p) (by assumption) pr'

private theorem split_odd (h : IsCoprime a T) (sum : a+b=2*T)
    (e : a*b=y^3) (nd : ¬2 ∣ a) (sa : |a| < 2^258) (sb : |b| < 2^258)
    (lo : 72 ≤ k) (t : T=(p:ℤ)^k) (pr : p=2 ∨ p=3 ∨ p=5 ∨ p=7) : False := by
  have two : IsCoprime a 2 := Int.isCoprime_iff_nat_coprime.mpr
    (Nat.prime_two.coprime_iff_not_dvd.mpr (fun f => nd (divide.mp f))).symm
  have cp : IsCoprime a b := by
    have q := (two.mul_right h).add_mul_right_right (-1)
    rwa [show 2*T+ -1*a = b by linarith] at q
  obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd cp (by decide : Odd 3) e
  have c := (cp.of_isCoprime_of_dvd_left (dvd_pow_self u (by decide : 3 ≠ 0))).of_isCoprime_of_dvd_right
    (dvd_pow_self v (by decide : 3 ≠ 0))
  rw [t] at sum
  rcases pr with small|large
  · have z := small_cubes (i:=k+1) (j:=0) c (by rw [sum,small,pow_succ' 2 k]; simp [Int.natAbs_mul,Int.natAbs_pow])
    rw [sum,small] at z
    norm_num [Int.natAbs_mul,Int.natAbs_pow] at z
    have f := Nat.pow_le_pow_right (n:=2) (by decide) lo
    omega
  rcases large with small|large
  · have z := small_cubes (i:=1) (j:=k) c (by simp [sum,small,Int.natAbs_mul,Int.natAbs_pow])
    rw [sum,small] at z
    norm_num [Int.natAbs_mul,Int.natAbs_pow] at z
    have f := Nat.pow_le_pow_right (n:=3) (by decide) lo
    omega
  rcases large with rfl|rfl
  · apply p5_sum1 (k:=k) _ (moduli c (by decide))
    refine ⟨by decide,lo,by decide,cube_bound sa,cube_bound sb,?_⟩
    unfold Form.value
    linear_combination sum
  · apply p7_sum1 (k:=k) _ (moduli c (by decide))
    refine ⟨by decide,lo,by decide,cube_bound sa,cube_bound sb,?_⟩
    unfold Form.value
    linear_combination sum

theorem no_split (h : IsCoprime x T) (e : x^2-T^2=y^3)
    (lo : 72 ≤ k) (t : T=(p:ℤ)^k) (pr : p=2 ∨ p=3 ∨ p=5 ∨ p=7)
    (sep : 9*T^2 < y^3) (sm : y < (2^85:ℤ)^2) : False := by
  have y3 : y^3 < (2:ℤ)^510 := by
    have yn : 0 ≤ y := by
      by_contra! h
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h.le (sq_nonneg y),sq_nonneg T]
    exact (pow_lt_pow_left₀ sm yn (by decide : 3 ≠ 0)).trans_le (by decide +kernel)
  have ux : |x| < 2^256 := abs_lt_of_sq_lt_sq (by linarith) (by positivity)
  have ut : |T| < 2^256 := abs_lt_of_sq_lt_sq (by linarith) (by positivity)
  have sa : |x+T| < 2^258 := (abs_add_le x T).trans_lt (by linarith)
  have sb : |T-x| < 2^258 := (abs_sub T x).trans_lt (by linarith)
  have cp : IsCoprime (x+T) T := by simpa using h.add_mul_left_left 1
  have sum : (x+T)+(T-x) = 2*T := by ring
  have f : (x+T)*(T-x) = (-y)^3 := by linear_combination -e
  by_cases d : 2 ∣ x+T
  · exact split_even cp sum f d sa sb lo t pr
  · exact split_odd cp sum f d sa sb lo t pr

end Mordell
