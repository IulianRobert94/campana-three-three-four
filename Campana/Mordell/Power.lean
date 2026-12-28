/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Mordell.Directions
public import Campana.Mordell.Height
public import Campana.Mordell.Split
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Pass from the sparse alternatives to primitive quadratic norm equations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Mordell
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {x y T D u v a b c : ℤ}
variable {Z : ℤ} {p m k : ℕ}

theorem extract (e : Z.natAbs=p^m) :
    ∃ D : ℤ, (D = 1 ∨ D = -1 ∨ D = -(p:ℤ) ∨ D=p) ∧
      Z = D*((p:ℤ)^(m/2))^2 := by
  have sm : m=2*(m/2) ∨ m=1+2*(m/2) := by omega
  have z : Z=(p:ℤ)^m ∨ Z= -(p:ℤ)^m := by
    simpa only [e,Nat.cast_pow] using Int.natAbs_eq Z
  have f : (p:ℤ)^(2*(m/2))=((p:ℤ)^(m/2))^2 := by rw [mul_comm 2,pow_mul]
  rcases sm with l|l
  · rw [l,f] at z
    rcases z with z|z
    · exact ⟨1,.inl rfl,by rw [one_mul,z]⟩
    · exact ⟨-1,.inr (.inl rfl),by rw [neg_one_mul,z]⟩
  rw [l,pow_add,pow_one,f] at z
  rcases z with z|z
  · exact ⟨_,.inr (.inr (.inr rfl)),z⟩
  exact ⟨_,.inr (.inr (.inl rfl)),by rwa [neg_mul]⟩

private theorem run (big : 1 < y) (lim : y < (2^85:ℤ)^2)
    (thin : 2 ∣ Z.natAbs → y < (2^70:ℤ)^2)
    (sep : 9*(Z.natAbs:ℤ) < y^3) (sum : -(y^3)+x^2=Z)
    (cop : IsCoprime (-(y^3)) (x^2)) (pr : p=2 ∨ p=3 ∨ p=5 ∨ p=7)
    (lo : 72 ≤ k) (hi : k ≤ 194)
    (d : D = 1 ∨ D = -1 ∨ D = -(p:ℤ) ∨ D=p)
    (e : Z = D*((p:ℤ)^k)^2) : False := by
  let R := (p:ℤ)^k
  have hp : p.Prime := by rcases pr with rfl|rfl|rfl|rfl <;> decide
  have eq : x^2-D*R^2=y^3 := by dsimp [R]; linarith
  have td : R ∣ Z := by
    rw [e]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _
  have xd : x ∣ x^2 := dvd_pow_self _ (by decide)
  have yd : y ∣ -(y^3) := dvd_neg.mpr (dvd_pow_self _ (by decide))
  have cx := (cop.of_isCoprime_of_dvd_left yd).of_isCoprime_of_dvd_right xd
  have cyz : IsCoprime (-(y^3)) Z := by
    rw [← sum,add_comm]
    simpa only [mul_one] using cop.add_mul_left_right 1
  have cxz : IsCoprime (x^2) Z := by
    rw [← sum]
    simpa only [mul_one] using cop.symm.add_mul_left_right 1
  have cyt := (cyz.of_isCoprime_of_dvd_left yd).of_isCoprime_of_dvd_right td
  have cxt := (cxz.of_isCoprime_of_dvd_left xd).of_isCoprime_of_dvd_right td
  have re : R.natAbs=p^k := by simp [R,Int.natAbs_pow]
  have sep' : 9*|D| * R^2 < y^3 := by
    rw [e,Int.natAbs_mul,Int.natAbs_pow,Nat.cast_mul,Nat.cast_pow,Int.natAbs_sq,Int.natCast_natAbs] at sep
    dsimp [R]
    linarith
  rcases d with rfl|d
  · rw [one_mul] at eq
    rw [abs_one,mul_one] at sep'
    exact no_split cxt eq lo rfl pr sep' lim
  have r : 1 ≤ |D| ∧ |D| ≤ 7 := by rw [Int.abs_eq_natAbs]; omega
  have dis : D < 0 ∨ D=2 ∨ D=3 ∨ D=5 ∨ D=7 := by omega
  obtain ⟨u,v,a,b,c,h⟩ := descend big cyt cx dis eq
  have m := model h r eq sep'
  have w : Window p y R := by
    refine ⟨hp,by rw [re]; exact pow_dvd_pow p lo,?_,?_,by omega,?_⟩
    · exact Int.natAbs_ne_zero.mp (re.symm ▸ pow_ne_zero k hp.ne_zero)
    · intro l
      exact cop_not cyt hp.one_lt (divide.mpr l) (by rw [re]; exact dvd_pow_self _ (by omega))
    · intro ep
      apply thin
      apply dvd_trans _ (Int.natAbs_dvd_natAbs.mpr td)
      rw [re,ep]
      exact dvd_pow_self _ (by omega)
  rcases pr with rfl|rfl|rfl|rfl
  · exact dyadic w (by omega) m lo hi
  · exact triadic w (by omega) m
  · rcases d with rfl|rfl|rfl
    · exact w.negative1_5 m lo lim
    · exact w.negative5_5 m lo lim
    · exact w.positive5_5 m lo lim
  · rcases d with rfl|rfl|rfl
    · exact w.negative1_7 m lo lim
    · exact w.negative7_7 m lo lim
    · exact w.positive7_7 m lo lim

theorem no_square_cube (s : Data (-(y^3)) (x^2) Z) (cop : IsCoprime (-(y^3)) (x^2))
    (fz : IsKFull 145 Z.natAbs) (nz : 1 < Z.natAbs) : False := by
  have fx : IsKFull 3 (-(y^3)).natAbs := by
    rw [Int.natAbs_neg,Int.natAbs_pow]
    exact fun _ hp d => pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow d) _
  have fy : IsKFull 2 (x^2).natAbs := by
    rw [Int.natAbs_pow]
    exact fun _ hp d => pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow d) _
  have sparse := Limits.alternatives s fx fy fz nz
  have positive := Int.natAbs_pos.mpr s.hz
  have ge : 2^145 ≤ Z.natAbs := by
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd nz.ne'
    exact (Nat.pow_le_pow_left hp.two_le 145).trans (Nat.le_of_dvd positive (fz p hp d))
  have odd (nd : ¬ 2 ∣ Z.natAbs) : 2^210 ≤ Z.natAbs := by
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd nz.ne'
    have h : p ≠ 2 := by rintro rfl; contradiction
    have l : 3 ≤ p := by have := hp.two_le; omega
    exact (by decide +kernel : 2^210 ≤ 3^145).trans
      ((Nat.pow_le_pow_left l 145).trans (Nat.le_of_dvd positive (fz p hp d)))
  obtain ⟨sep,lim,thin⟩ := cancel s (Limits.deep_of_full s fx fy fz) ge odd
  obtain ⟨big,up,extra⟩ := cube_size s.sum sep lim s.hz
  have small := fun d => even_size (thin d)
  rcases sparse with ⟨k,lo,hi,e⟩|⟨k,lo,hi,e⟩|⟨k,lo,hi,e⟩|⟨k,lo,hi,e⟩ <;>
    obtain ⟨D,d,t⟩ := extract e
  · exact run big up small extra s.sum cop (.inl rfl) (by omega) (by omega) d t
  · exact run big up small extra s.sum cop (.inr (.inl rfl)) (by omega) (by omega) d t
  · exact run big up small extra s.sum cop (.inr (.inr (.inl rfl))) (by omega) (by omega) d t
  · exact run big up small extra s.sum cop (.inr (.inr (.inr rfl))) (by omega) (by omega) d t

end Mordell
