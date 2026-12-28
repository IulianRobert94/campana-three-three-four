/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import OrderBound.Witnesses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! No primitive nonunit signed sum of two cube-full integers has order at least 145 everywhere. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace OrderBound
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {X Y Z : ℤ}

private theorem parity (s : Problem X Y Z) (even : 2^145 ∣ Z.natAbs) : Odd X.natAbs := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  have two : δ p = 1 := by norm_num [δ,p]
  have z := (val_two_ne s.hz two).mp (dvd_trans (by decide : 2 ∣ 2^145) even)
  have x := (s.zunit p z).1
  apply Nat.coprime_two_left.mp
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  intro d
  exact (val_two_ne s.hx two).mp d x

private theorem pieces {n t : ℕ} (h : Odd n) (small : n < 2^165)
    (e : n = residual n*t^3) :
    Odd (residual n) ∧ Odd t ∧ t < 2^55 := by
  have f : Odd (residual n*t^3) := by rwa [← e]
  obtain ⟨a,b⟩ := Nat.odd_mul.mp f
  refine ⟨a,(Nat.odd_pow_iff (by decide : 3 ≠ 0)).mp b,?_⟩
  have u := Nat.odd_iff.mp a
  by_contra! bad
  have m := Nat.mul_le_mul (show 1 ≤ residual n by omega) (Nat.pow_le_pow_left bad 3)
  omega

theorem ordered (s : Problem X Y Z) (hi : Y.natAbs ≤ X.natAbs) : False := by
  obtain ⟨even,_,hsize,prod⟩ := region s hi
  have r := Ratio.separation s hi
  have d : X.natAbs = Y.natAbs+Z.natAbs := by have := s.sum; omega
  have ne : X.natAbs ≠ Y.natAbs := by have := s.nonunit; omega
  have cg : X.natAbs ≡ Y.natAbs [MOD modulus] := by
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' hi,d,Nat.add_sub_cancel_left]
    exact even
  obtain ⟨x,xe⟩ := split_cube (Int.natAbs_pos.mpr s.hx)
  obtain ⟨y,ye⟩ := split_cube (Int.natAbs_pos.mpr s.hy)
  obtain ⟨ax,hx,bx⟩ := pieces (parity s even) hsize xe
  obtain ⟨ay,hy,byy⟩ := pieces (parity s.swap even) (hi.trans_lt hsize) ye
  obtain ⟨u,v,k⟩ := certificate (Nat.odd_iff.mp ax) (Nat.odd_iff.mp ay) prod
  exact ne (xe.trans ((k.sound ax hx hy bx byy (by rwa [← xe,← ye])).trans ye.symm))

theorem impossible (s : Problem X Y Z) : False := by
  rcases le_total Y.natAbs X.natAbs with h|h
  · exact ordered s h
  · exact ordered s.swap h

/-- Order 145 in the notation of Pineda Montoya, Section 10. -/
theorem signed {A B C : ℤ} {j : ℕ} (hj : 145 ≤ j)
    (sum : A = B+C) (big : 1 < A.natAbs) (hb : B ≠ 0) (hc : C ≠ 0)
    (hp : B.natAbs.Coprime C.natAbs) (fb : IsKFull 3 B.natAbs)
    (fc : IsKFull 3 C.natAbs) (fa : IsKFull j A.natAbs) : False := by
  have cop : B.natAbs.Coprime A.natAbs := by
    change Int.gcd B A = 1
    rw [sum,add_comm,Int.gcd_add_self_right]
    exact hp
  have g : IsKFull 145 A.natAbs := fun p pr d =>
    dvd_trans (pow_dvd_pow p hj) (fa p pr d)
  exact impossible ⟨primitive_of_coprime hb hc (by omega) sum.symm cop,fb,fc,g,big⟩

/-- Each such nonunit signed sum has a prime of positive order at most 144. -/
theorem witness {A B C : ℤ} (sum : A = B+C) (big : 1 < A.natAbs)
    (hb : B ≠ 0) (hc : C ≠ 0) (hp : B.natAbs.Coprime C.natAbs)
    (fb : IsKFull 3 B.natAbs) (fc : IsKFull 3 C.natAbs) :
    ∃ p : ℕ, p.Prime ∧ p ∣ A.natAbs ∧ ¬ p^145 ∣ A.natAbs := by
  by_contra! h
  exact signed le_rfl sum big hb hc hp fb fc h

end OrderBound

#check OrderBound.signed
#check OrderBound.witness
#print axioms OrderBound.Ratio.separation
#print axioms OrderBound.height
#print axioms OrderBound.region
#print axioms OrderBound.split_cube
#print axioms OrderBound.good.sound
#print axioms OrderBound.certificate
#print axioms OrderBound.ordered
#print axioms OrderBound.signed
#print axioms OrderBound.witness
