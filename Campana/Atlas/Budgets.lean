/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Height
public import Campana.Atlas.Map45
public import Campana.Atlas.Map54
public import Campana.Atlas.Map37
public import Campana.Atlas.Map73
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Finite prime supports and explicit costs of the four charts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

private theorem pay_power {p : Nat.Primes} {n a k R : ℕ}
    (ident : a = p.val) (pos : 0 < n) (nonzero : 0 < R)
    (lt : n < a^k) (div : a^k ∣ R) :
    LocalJet.budget n p ≤ ν p R := by
  subst a
  have la := Nat.log_lt_of_lt_pow pos.ne' lt
  have lb := (p.property.pow_dvd_iff_le_factorization nonzero.ne').mp div
  unfold LocalJet.budget ν
  rw [Int.natAbs_natCast]
  exact_mod_cast (show 1+Nat.log p.val n ≤ R.factorization p.val by omega)

theorem plan45 : Budget .fourth map45.s 410832000 29 8593 131 := by
  constructor
  · intro p h
    have d : map45.s.D ∣ (2*3*5*317)^26 := by decide +kernel
    have hz := p.property.dvd_of_dvd_pow (dvd_trans h d)
    simp only [p.property.dvd_mul] at hz
    rcases hz with ((h1|h2)|h3)|h4
    · apply pay_power (k:=7) (((show Nat.Prime 2 by decide +kernel).dvd_iff_eq
        p.property.ne_one).mp h1) <;> decide +kernel
    · apply pay_power (k:=4) (((show Nat.Prime 3 by decide +kernel).dvd_iff_eq
        p.property.ne_one).mp h2) <;> decide +kernel
    · apply pay_power (k:=3) (((show Nat.Prime 5 by decide +kernel).dvd_iff_eq
        p.property.ne_one).mp h3) <;> decide +kernel
    · apply pay_power (k:=1) (((show Nat.Prime 317 by decide +kernel).dvd_iff_eq
        p.property.ne_one).mp h4) <;> decide +kernel
  · constructor <;> decide +kernel
  · decide
  · decide +kernel
  · decide +kernel
  all_goals
    norm_num [LocalJet.Mode.rate,LocalJet.Mode.first,LocalJet.Mode.second,LocalJet.Mode.scale,
      LocalJet.Mode.geo,Shape.n,Spec.deg,show map45.s.bits=103 by rfl,
      show map45.s.n=6 by rfl,show map45.s.weight=102 by rfl]

theorem plan54 : Budget .fourth map54.s 1296000 21 8593 131 := by
  constructor
  · intro p h
    have d : map54.s.D ∣ (2*3*5)^26 := by decide +kernel
    have hz := p.property.dvd_of_dvd_pow (dvd_trans h d)
    simp only [p.property.dvd_mul] at hz
    rcases hz with (h1|h2)|h3
    · apply pay_power (k:=7) (((show Nat.Prime 2 by decide +kernel).dvd_iff_eq
        p.property.ne_one).mp h1) <;> decide +kernel
    · apply pay_power (k:=4) (((show Nat.Prime 3 by decide +kernel).dvd_iff_eq
        p.property.ne_one).mp h2) <;> decide +kernel
    · apply pay_power (k:=3) (((show Nat.Prime 5 by decide +kernel).dvd_iff_eq
        p.property.ne_one).mp h3) <;> decide +kernel
  · constructor <;> decide +kernel
  · decide
  · decide +kernel
  · decide +kernel
  all_goals
    norm_num [LocalJet.Mode.rate,LocalJet.Mode.first,LocalJet.Mode.second,LocalJet.Mode.scale,
      LocalJet.Mode.geo,Shape.n,Spec.deg,show map54.s.bits=70 by rfl,
      show map54.s.n=6 by rfl,show map54.s.weight=69 by rfl]

theorem plan37 : Budget .cubic map37.s 281268868608 39 29220 360 := by
  constructor
  · intro p h
    have d : map37.s.D ∣ (2*3*7*13)^185 := by decide +kernel
    have hz := p.property.dvd_of_dvd_pow (dvd_trans h d)
    simp only [p.property.dvd_mul] at hz
    rcases hz with ((h1|h2)|h3)|h4
    · apply pay_power (k:=9) (((show Nat.Prime 2 by decide +kernel).dvd_iff_eq
        p.property.ne_one).mp h1) <;> decide +kernel
    · apply pay_power (k:=6) (((show Nat.Prime 3 by decide +kernel).dvd_iff_eq
        p.property.ne_one).mp h2) <;> decide +kernel
    · apply pay_power (k:=3) (((show Nat.Prime 7 by decide +kernel).dvd_iff_eq
        p.property.ne_one).mp h3) <;> decide +kernel
    · apply pay_power (k:=3) (((show Nat.Prime 13 by decide +kernel).dvd_iff_eq
        p.property.ne_one).mp h4) <;> decide +kernel
  · constructor <;> decide +kernel
  · decide
  · decide +kernel
  · decide +kernel
  all_goals
    norm_num [LocalJet.Mode.rate,LocalJet.Mode.first,LocalJet.Mode.second,LocalJet.Mode.scale,
      LocalJet.Mode.geo,Shape.n,Spec.deg,show map37.s.bits=999 by rfl,
      show map37.s.n=22 by rfl,show map37.s.weight=817 by rfl]

theorem plan73 : Budget .cubic map73.s 236716494336 38 29220 360 := by
  constructor
  · intro p h
    have d : map73.s.D ∣ (2*3*7*43)^24 := by decide +kernel
    have hz := p.property.dvd_of_dvd_pow (dvd_trans h d)
    simp only [p.property.dvd_mul] at hz
    rcases hz with ((h1|h2)|h3)|h4
    · apply pay_power (k:=9) (((show Nat.Prime 2 by decide +kernel).dvd_iff_eq
        p.property.ne_one).mp h1) <;> decide +kernel
    · apply pay_power (k:=6) (((show Nat.Prime 3 by decide +kernel).dvd_iff_eq
        p.property.ne_one).mp h2) <;> decide +kernel
    · apply pay_power (k:=3) (((show Nat.Prime 7 by decide +kernel).dvd_iff_eq
        p.property.ne_one).mp h3) <;> decide +kernel
    · apply pay_power (k:=2) (((show Nat.Prime 43 by decide +kernel).dvd_iff_eq
        p.property.ne_one).mp h4) <;> decide +kernel
  · constructor <;> decide +kernel
  · decide
  · decide +kernel
  · decide +kernel
  all_goals
    norm_num [LocalJet.Mode.rate,LocalJet.Mode.first,LocalJet.Mode.second,LocalJet.Mode.scale,
      LocalJet.Mode.geo,Shape.n,Spec.deg,show map73.s.bits=120 by rfl,
      show map73.s.n=24 by rfl,show map73.s.weight=150 by rfl]

end Atlas
