/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Mordell.Cubes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! One vector in a small rectangle suffices for quadratic descent. The rectangle is asymmetric for a square modulus. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Mordell
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {x y T D u v a b c : ℤ}

private theorem rectangle {n : ℕ} (big : 1 < n) :
    ∃ r s : ℕ, r*r ≤ n ∧ s*s < n ∧ n < (r+1)*(s+1) := by
  let r := n.sqrt
  have b : r*r ≤ n := Nat.sqrt_le n
  by_cases q : r*r=n
  · have rp : r ≠ 0 := by intro e; rw [e] at q; simp at q; omega
    refine ⟨r,r-1,b,?_,?_⟩
    · rw [← q]
      exact Nat.mul_self_lt_mul_self (by omega)
    · rw [show r-1+1=r by omega,add_mul,one_mul,q]
      omega
  exact ⟨r,r,b,lt_of_le_of_ne b q,Nat.lt_succ_sqrt n⟩

private theorem collision (x T : ℤ) {n : ℕ} (big : 1 < n) :
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ u^2 ≤ n ∧ v^2 < n ∧
      (n:ℤ) ∣ T*u-x*v := by
  obtain ⟨r,s,hr,hs,sz⟩ := rectangle big
  have : NeZero n := ⟨by omega⟩
  let f (z : Fin (r+1) × Fin (s+1)) : ZMod n :=
    ((T * (z.1.val:ℤ)-x*z.2.val : ℤ) : ZMod n)
  obtain ⟨⟨i,j⟩,⟨k,l⟩,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa only [ZMod.card,Fintype.card_prod,Fintype.card_fin] using sz)
  dsimp only [f] at e
  refine ⟨(i.val:ℤ)-k.val,(j.val:ℤ)-l.val,?_,?_,?_,?_⟩
  · by_contra! h
    apply ne
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  · have bound : ((i.val:ℤ)-k.val).natAbs ≤ r := by omega
    rw [← Int.natAbs_sq]
    exact_mod_cast (show ((i.val:ℤ)-k.val).natAbs^2 ≤ n by
      rw [sq]; exact (Nat.mul_le_mul bound bound).trans hr)
  · have bound : ((j.val:ℤ)-l.val).natAbs ≤ s := by omega
    rw [← Int.natAbs_sq]
    exact_mod_cast (show ((j.val:ℤ)-l.val).natAbs^2 < n by
      rw [sq]; exact (Nat.mul_le_mul bound bound).trans_lt hs)
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [show T*((i.val:ℤ)-k.val)-x*((j.val:ℤ)-l.val) =
      (T*i.val-x*j.val)-(T*k.val-x*l.val) by ring,Int.cast_sub,e,sub_self]

theorem vector (big : 1 < y) (ct : IsCoprime y T) (cx : IsCoprime y x) :
    ∃ u v : ℤ, u ≠ 0 ∧ v ≠ 0 ∧ u^2 ≤ y ∧ v^2 < y ∧ y ∣ T*u-x*v := by
  obtain ⟨u,v,nz,hu,hv,h⟩ := collision x T (by omega : 1 < y.natAbs)
  rw [Int.natAbs_of_nonneg (by omega : 0 ≤ y)] at hu hv h
  have small {w : ℤ} (q : w^2 ≤ y) (d : y ∣ w) (a : w ≠ 0) : False := by
    have le := Nat.le_of_dvd (Int.natAbs_pos.mpr a) (Int.natAbs_dvd_natAbs.mpr d)
    have t : y ≤ (w.natAbs:ℤ) := by omega
    rw [← Int.natAbs_sq] at q
    nlinarith
  refine ⟨u,v,?_,?_,hu,hv,h⟩
  · intro q
    rw [q,mul_zero,zero_sub,dvd_neg] at h
    exact small hv.le (cx.dvd_of_dvd_mul_left h) (nz.resolve_left (not_not.mpr q))
  · intro q
    rw [q,mul_zero,sub_zero] at h
    exact small hu (ct.dvd_of_dvd_mul_left h) (nz.resolve_right (not_not.mpr q))

private theorem no_ratio {p : ℕ} (hp : p.Prime) (nv : v ≠ 0) (e : u^2=(p:ℤ)*v^2) :
    False := by
  have z := congrArg Int.natAbs e
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast] at z
  have nv' := Int.natAbs_ne_zero.mpr nv
  have h := congrArg (fun m : ℕ => m.factorization p) z
  rw [Nat.factorization_mul hp.ne_zero (pow_ne_zero _ nv'),Nat.factorization_pow,
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
    hp.factorization_self,smul_eq_mul,smul_eq_mul] at h
  omega

theorem norm_ne (dis : D < 0 ∨ D=2 ∨ D=3 ∨ D=5 ∨ D=7) (nu : u ≠ 0) (nv : v ≠ 0) :
    u^2-D*v^2 ≠ 0 := by
  intro e
  rcases dis with neg|rfl|rfl|rfl|rfl
  · nlinarith [sq_pos_of_ne_zero nu,mul_nonpos_of_nonpos_of_nonneg neg.le (sq_nonneg v)]
  · exact no_ratio Nat.prime_two nv (sub_eq_zero.mp e)
  · exact no_ratio Nat.prime_three nv (sub_eq_zero.mp e)
  · exact no_ratio (p:=5) (by decide) nv (sub_eq_zero.mp e)
  · exact no_ratio (p:=7) (by decide) nv (sub_eq_zero.mp e)

end Mordell
