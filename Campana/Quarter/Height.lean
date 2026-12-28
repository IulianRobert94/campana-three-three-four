/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Quarter.Packet
public import Campana.Quarter.Arch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! A prime-order obstruction for signatures (2,4,145) and (2,5,145). -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Quarter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Real
variable {X Y Z : ℤ} {d M c rate : ℝ}

private theorem estimate (s : Data X Y Z) (o : Fine X Y Z rate d)
    (hz : 145*log 2 ≤ log Z.natAbs) (big : Scale M c)
    (hx : (X.natAbs:ℝ)/Z.natAbs ≤ M^2) :
    rate/4*log X.natAbs - log Z.natAbs/4 - d/4*log 2 ≤ log M/2 + log c + 2.022 := by
  obtain ⟨u,v,f⟩ := roots_exist X Z
  obtain ⟨y,hy⟩ := square.exists_root Qbar
  obtain ⟨R,hcard,stable,avoid,mem⟩ := enclosure s f y
  have inside (i) : orientPair u v i / 1 ∈ R := by simpa only [div_one] using mem i
  have sg : HasPrimeSum (gain X Z rate d)
      (rate/4*log X.natAbs - log Z.natAbs/4 - d/4*log 2) :=
    (((HasPrimeSum.factorization X.natAbs).const_mul (rate/4)).sub
      ((HasPrimeSum.factorization Z.natAbs).div_const 4)).sub (HasPrimeSum.two.const_mul (d/4))
  have sc : HasPrimeSum (cap Z) (-log Z.natAbs/4) :=
    (HasPrimeSum.factorization Z.natAbs).neg.div_const 4
  have ge := Brocard.spectral_input square y R (orientPair u v) (fun _ => 1)
    level (log c+log M/2) (gain X Z rate d) (cap Z)
    hy stable avoid inside (by norm_num [level]) sg.fin sc.fin (by
      intro i σ
      rw [map_one]
      have E := congrArg σ (f.each i)
      simp only [map_mul,map_pow,map_one,map_ofNat,map_sub,map_intCast,map_div₀] at E
      exact arch E big hx) (packet s o f) (by
      rw [sc.eq]
      have cm : -0.1 ≤ log c := by
        rcases big with ⟨_,rfl⟩|⟨_,rfl⟩ <;> beal_num
      have l : 1 ≤ M := by rcases big with h|h <;> linarith
      linarith only [hz,log_two_gt_d9,cm,log_nonneg l])
  have rc : 0 < R.card := Finset.card_pos.mpr ⟨_,mem (true,true)⟩
  have frame : log ((square.n:ℝ)*R.card/2) ≤ log 8 := by
    apply log_le_log
    · have hp := square.n_pos
      positivity
    · have bound : (R.card:ℝ) ≤ 8 := by exact_mod_cast hcard
      norm_num [Shape.n]
      linarith
  have cmp := max_le_max (le_refl (0:ℝ)) (add_le_add_left frame (budget level))
  rw [sg.eq] at ge
  linarith only [ge,cmp,expense]

theorem height (s : Data X Y Z) (o : Fine X Y Z rate d)
    (hz : 145*log 2 ≤ log Z.natAbs) (scale : Scale (√((X.natAbs:ℝ)/Z.natAbs)) c) :
    (rate-1)/4*log X.natAbs ≤ log c + 2.022 + d/4*log 2 := by
  have x : (0:ℝ) < X.natAbs := by exact_mod_cast Int.natAbs_pos.mpr s.hx
  have z : (0:ℝ) < Z.natAbs := by exact_mod_cast Int.natAbs_pos.mpr s.hz
  have cmp : 0 < (X.natAbs:ℝ)/Z.natAbs := by positivity
  have v := estimate s o hz scale (Real.sq_sqrt cmp.le).ge
  rw [log_sqrt cmp.le,log_div x.ne' z.ne'] at v
  linarith only [v]

private theorem discrete (p : Nat.Primes) (X : ℤ) (h : ν p X < 6) : ν p X ≤ 5 := by
  unfold ν at *
  norm_cast at *
  omega

private theorem odd (s : Data X Y Z) (o : Limits.Deep X Y Z)
    (fx : IsKFull 4 X.natAbs) (hz : 145*log 3 ≤ log Z.natAbs) : False := by
  have ge : 145*log 2 ≤ log Z.natAbs := by
    linarith only [hz,log_two_lt_d9,log_three_gt_d9]
  have sep : 30^2 < (X.natAbs:ℝ)/Z.natAbs := by
    by_contra! h
    have q := Limits.comparison s o ge (by norm_num) h
    rw [show (30:ℝ)+2=2^5 by norm_num,log_pow,Nat.cast_ofNat] at q
    linarith only [hz,q,log_three_gt_d9,log_two_lt_d9]
  have g : Fine X Y Z 1.092 10.7 := by
    refine ⟨o,?_,by norm_num,fun _ _ => le_rfl⟩
    intro p
    have a : ν p X = 0 ∨ 4 ≤ ν p X := by
      simpa only [Nat.cast_ofNat] using order s.hx fx p
    exact a.imp_right fun h => ⟨h,.inl rfl,discrete p X⟩
  have t := height s g ge (.inr ⟨Real.le_sqrt_of_sq_le sep.le,rfl⟩ : Scale _ 0.93)
  have z : (0:ℝ) < Z.natAbs := by exact_mod_cast Int.natAbs_pos.mpr s.hz
  have m := log_lt_log (by positivity) ((lt_div_iff₀ z).mp sep)
  rw [log_mul (by positivity) z.ne'] at m
  rw [log_pow,Nat.cast_ofNat] at m
  have num : 166 < 2*log 30 + 145*log 3 := by beal_num
  have lo : 166 < log X.natAbs := num.trans_le ((add_le_add le_rfl hz).trans m.le)
  have up : log 0.93 + 2.022 + 10.7/4*log 2 ≤ 3.81 := by beal_num
  linarith only [t,up,lo]

private theorem fee_two (s : Data X Y Z) (even : 2 ∣ Z.natAbs)
    (p : Nat.Primes) (hp : ν p Z = 0) : 10.7*δ p ≤ 6*δ p := by
  have ne : p.val ≠ 2 := by
    intro e
    have l := (Nat.prime_two.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr s.hz)).mp even
    rw [ν,e] at hp
    norm_cast at hp
    omega
  simp [δ,ne]

theorem obstruction (s : Data X Y Z) (fx : IsKFull 4 X.natAbs) (fy : IsKFull 2 Y.natAbs)
    (fz : IsKFull 145 Z.natAbs) (big : 1 < Z.natAbs) :
    2 ∣ Z.natAbs ∧ ¬ IsKFull 5 X.natAbs := by
  have o := Limits.deep_of_full s (fx.mono (by decide)) fy fz
  have pos := Int.natAbs_pos.mpr s.hz
  have even : 2 ∣ Z.natAbs := by
    by_contra nd
    obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd big.ne'
    have ne : p ≠ 2 := by rintro rfl; contradiction
    have lo : 3 ≤ p := by have := hp.two_le; omega
    have lt := (Nat.pow_le_pow_left lo 145).trans (Nat.le_of_dvd pos (fz p hp dp))
    have hz := log_le_log (by positivity : 0 < (3:ℝ)^145)
      (show (3:ℝ)^145 ≤ Z.natAbs by exact_mod_cast lt)
    rw [log_pow,Nat.cast_ofNat] at hz
    exact odd s o fx hz
  refine ⟨even,?_⟩
  intro hi
  have lt := Nat.le_of_dvd pos (fz 2 Nat.prime_two even)
  have hz := log_le_log (by positivity : 0 < (2:ℝ)^145)
    (show (2:ℝ)^145 ≤ Z.natAbs by exact_mod_cast lt)
  rw [log_pow,Nat.cast_ofNat] at hz
  have q : Fine X Y Z 1.134 6 := by
    refine ⟨o,?_,le_rfl,fee_two s even⟩
    intro p
    have a : ν p X = 0 ∨ 5 ≤ ν p X := by
      simpa only [Nat.cast_ofNat] using order s.hx hi p
    exact a.imp_right fun h => ⟨by linarith,.inr ⟨rfl,h⟩,discrete p X⟩
  have sep := Limits.near s o hz even
  have t := height s q hz (.inl ⟨Real.le_sqrt_of_sq_le sep.le,rfl⟩ : Scale _ 1.43)
  have z : (0:ℝ) < Z.natAbs := by exact_mod_cast pos
  have m := log_lt_log (by positivity) ((lt_div_iff₀ z).mp sep)
  rw [log_mul (by positivity) z.ne',log_pow,Nat.cast_ofNat] at m
  have c : log 1.43 ≤ 0.36 := by beal_num
  linarith only [t,m,hz,c,log_two_gt_d9,log_three_gt_d9]

theorem no_fourth (s : Data X Y Z) (fx : IsKFull 4 X.natAbs) (fy : IsKFull 2 Y.natAbs)
    (fz : IsKFull 199 Z.natAbs) (big : 1 < Z.natAbs) : False := by
  have full := fz.mono (by decide : 145 ≤ 199)
  have o := Limits.deep_of_full s (fx.mono (by decide)) fy full
  have even := (obstruction s fx fy full big).1
  have pos := Int.natAbs_pos.mpr s.hz
  have lt := Nat.le_of_dvd pos (fz 2 Nat.prime_two even)
  have hz := log_le_log (by positivity : 0 < (2:ℝ)^199)
    (show (2:ℝ)^199 ≤ Z.natAbs by exact_mod_cast lt)
  rw [log_pow,Nat.cast_ofNat] at hz
  have ge : 145*log 2 ≤ log Z.natAbs := by linarith only [hz,log_two_gt_d9]
  have sep : 30^2 < (X.natAbs:ℝ)/Z.natAbs := by
    by_contra! h
    have q := Limits.charged s o ge (by norm_num) h
    rw [Limits.tariff,ite_eq_left even] at q
    have l : log (30+1.25) ≤ 3.443 := by beal_num
    linarith only [q,l,hz,log_two_gt_d9]
  have q : Fine X Y Z 1.092 6 := by
    refine ⟨o,?_,le_rfl,fee_two s even⟩
    intro p
    have a : ν p X = 0 ∨ 4 ≤ ν p X := by
      simpa only [Nat.cast_ofNat] using order s.hx fx p
    exact a.imp_right fun h => ⟨h,.inl rfl,discrete p X⟩
  have t := height s q ge (.inr ⟨Real.le_sqrt_of_sq_le sep.le,rfl⟩ : Scale _ 0.93)
  have z : (0:ℝ) < Z.natAbs := by exact_mod_cast pos
  have m := log_lt_log z (show (Z.natAbs:ℝ) < X.natAbs by linarith [(lt_div_iff₀ z).mp sep])
  have up : log 0.93+2.022+6/4*log 2 ≤ 3 := by beal_num
  linarith only [t,m,hz,up,log_two_gt_d9]

end Quarter
