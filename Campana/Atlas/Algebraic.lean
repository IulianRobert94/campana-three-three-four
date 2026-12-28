/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Fibre
public import Campana.Local.Degree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! A root of the pencil lies in a number field of degree at most six times the degree of the pencil. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open IntermediateField Polynomial

private theorem aeval_row {L : Type} [Field L] [Algebra L Qbar] (x : Row) (w : L) (t : Qbar) :
    aeval t (x.poly w) = x.value (algebraMap L Qbar w) (t^2) := by
  induction x with
  | nil => exact map_zero (aeval t)
  | cons a x ih =>
    unfold Row.poly at *
    rw [Row.value,← Six.ev_map,map_add,aeval_C,Six.ev_map,map_mul,map_pow,aeval_X,ih,Row.value]

private theorem generator {w : Qbar} {g : Six} (hw : g.Root w) :
    aeval w (g.gen ℚ) = 0 := by
  rw [Six.gen,map_sub,map_pow,aeval_X,sub_eq_zero]
  have h := Six.ev_map (aeval w (R:=ℚ)).toRingHom g X
  change aeval w (g.ev X) = g.ev (aeval w X) at h
  rw [h,aeval_X]
  exact hw

theorem control {A B D : ℤ} {r : Cover} {w t : Qbar} {p : Nat.Primes}
    (hr : Good r) (d : Data A B D) (hw : r.s.g.Root w)
    (ht : pencil r.front w (A:Qbar) D t = 0)
    (σ : Qbar →+* PadicAlgCl p.val) :
    LocalJet.Control (σ t) (LocalJet.budget (6*(2*r.s.n)) p) := by
  let L := ℚ⟮w⟯
  have int : IsIntegral ℚ w := (Algebra.IsAlgebraic.isAlgebraic w).isIntegral
  let _ := IntermediateField.adjoin.finiteDimensional int
  let _ : NumberField L := NumberField.mk
  have rnk : Module.finrank ℚ L ≤ 6 := (LocalJet.rank_one
    (r.s.g.gen_ne ℚ) (generator hw)).trans (r.s.g.degree_gen ℚ).le
  let b := AdjoinSimple.gen ℚ w
  have br : r.s.g.Root b := by
    apply (algebraMap L Qbar).injective
    rw [map_pow,Six.ev_map]
    exact hw
  have x : (A:L) ≠ 0 := by exact_mod_cast d.hx
  have z : (D:L) ≠ 0 := by exact_mod_cast d.hz
  apply LocalJet.tower (hr.ne br x z) _ _ σ
  · rw [pen,map_add,map_mul,map_mul,aeval_C,aeval_C,aeval_row,aeval_row,map_intCast,map_intCast]
    exact ht
  · rw [hr.degree br x z]
    exact Nat.mul_le_mul_right _ rnk

end Atlas
