/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Budgets
public import Campana.Except
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Both orientations of the two minimal signatures with an entry of order two. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Campana (FullAway)
variable {X Y Z : ℤ} {U : ℕ}

private theorem regular {s : Spec} (d : Data X Y Z) (hu : 1 ≤ U)
    (fx : FullAway U s.k X.natAbs) (fy : FullAway U 2 Y.natAbs)
    (fz : FullAway U s.l Z.natAbs) (p : Nat.Primes) : Orders s p X Y Z ∨ 1 ≤ ν p U := by
  by_cases e : p.val ∣ U
  · exact .inr (FullAway.cost hu e)
  exact .inl ⟨fx.at_prime d.hx p e,by simpa only [Nat.cast_ofNat] using fy.at_prime d.hy p e,
    fz.at_prime d.hz p e⟩

private theorem two_charts (r u : Cover) (hr : Good r) (hu : Good u)
    {A : LocalJet.Mode} {R W S V N E : ℕ} (a : Budget A r.s R W N E) (b : Budget A u.s S V N E)
    (P : ℕ) (defP : P=N+1) (swap₁ : r.s.k = u.s.l) (swap₂ : r.s.l = u.s.k) (pos : 1 ≤ U)
    (hx : X≠0) (hy : Y≠0) (hz : Z≠0) (eq : X+Y=Z) (cop : X.natAbs.Coprime Z.natAbs)
    (fx : FullAway U r.s.k X.natAbs) (fy : FullAway U 2 Y.natAbs)
    (fz : FullAway U r.s.l Z.natAbs) :
    max X.natAbs (max Y.natAbs Z.natAbs) < 2^P * U^E := by
  have sm : max X.natAbs Z.natAbs < 2^N * U^E := by
    rcases le_total Z.natAbs X.natAbs with h|h
    · rw [max_eq_left h]
      have d := primitive_of_coprime hx hy hz eq cop
      exact cutoff hr d a pos (regular d pos fx fy fz) h
    · rw [max_eq_right h]
      have d := primitive_of_coprime hz (neg_ne_zero.mpr hy) hx (by omega) cop.symm
      exact cutoff hu d b pos (regular (s:=u.s) d pos (swap₂ ▸ fz)
        (by rw [Int.natAbs_neg]; exact fy) (swap₁ ▸ fx)) h
  rw [defP,pow_succ,mul_right_comm]
  omega

theorem away245 (hu : 1 ≤ U) (hx : X≠0) (hy : Y≠0) (hz : Z≠0)
    (eq : X+Y=Z) (cop : X.natAbs.Coprime Z.natAbs)
    (fx : FullAway U 4 X.natAbs) (fy : FullAway U 2 Y.natAbs) (fz : FullAway U 5 Z.natAbs) :
    max X.natAbs (max Y.natAbs Z.natAbs) < 2^8594 * U^131 :=
  two_charts map45 map54 map45_good map54_good plan45 plan54 8594 rfl
    rfl rfl hu hx hy hz eq cop fx fy fz

theorem case245 (hx : X≠0) (hy : Y≠0) (hz : Z≠0)
    (eq : X+Y=Z) (cop : X.natAbs.Coprime Z.natAbs)
    (fx : IsKFull 4 X.natAbs) (fy : IsKFull 2 Y.natAbs) (fz : IsKFull 5 Z.natAbs) :
    max X.natAbs (max Y.natAbs Z.natAbs) < 2^8594 := by
  simpa only [one_pow,mul_one] using away245 (U:=1) le_rfl hx hy hz eq cop
    (.of_full fx) (.of_full fy) (.of_full fz)

theorem away237 (hu : 1 ≤ U) (hx : X≠0) (hy : Y≠0) (hz : Z≠0)
    (eq : X+Y=Z) (cop : X.natAbs.Coprime Z.natAbs)
    (fx : FullAway U 3 X.natAbs) (fy : FullAway U 2 Y.natAbs) (fz : FullAway U 7 Z.natAbs) :
    max X.natAbs (max Y.natAbs Z.natAbs) < 2^29221 * U^360 :=
  two_charts map37 map73 map37_good map73_good plan37 plan73 29221 rfl
    rfl rfl hu hx hy hz eq cop fx fy fz

theorem case237 (hx : X≠0) (hy : Y≠0) (hz : Z≠0)
    (eq : X+Y=Z) (cop : X.natAbs.Coprime Z.natAbs)
    (fx : IsKFull 3 X.natAbs) (fy : IsKFull 2 Y.natAbs) (fz : IsKFull 7 Z.natAbs) :
    max X.natAbs (max Y.natAbs Z.natAbs) < 2^29221 := by
  simpa only [one_pow,mul_one] using away237 (U:=1) le_rfl hx hy hz eq cop
    (.of_full fx) (.of_full fy) (.of_full fz)

end Atlas
