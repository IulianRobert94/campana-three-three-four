/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Cases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Sorting a primitive signed triple and locating a minimal hyperbolic signature. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Campana (FullAway)

def hyper (a b c : ℕ) := 1/(a:ℝ) + 1/(b:ℝ) + 1/(c:ℝ) < 1

structure Relation (U a b c : ℕ) (X Y Z : ℤ) : Prop where
  pos : 1 ≤ U
  ea : 2 ≤ a
  eb : 2 ≤ b
  ec : 2 ≤ c
  hyp : hyper a b c
  hx : X ≠ 0
  hy : Y ≠ 0
  hz : Z ≠ 0
  sum : X+Y+Z = 0
  xy : X.natAbs.Coprime Y.natAbs
  xz : X.natAbs.Coprime Z.natAbs
  yz : Y.natAbs.Coprime Z.natAbs
  fx : FullAway U a X.natAbs
  fy : FullAway U b Y.natAbs
  fz : FullAway U c Z.natAbs

variable {U a b c : ℕ} {X Y Z : ℤ}

private theorem lower {n k : ℕ} (lo : 2 ≤ n) (hi : n ≤ k) :
    1/(k:ℝ) ≤ 1/(n:ℝ) :=
  one_div_le_one_div_of_le (by exact_mod_cast (show 0<n by omega)) (by exact_mod_cast hi)

theorem minimal (ha : 2 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (h : hyper a b c) :
    (3 ≤ a ∧ 4 ≤ c) ∨ (4 ≤ b ∧ 5 ≤ c) ∨ (3 ≤ b ∧ 7 ≤ c) := by
  have hb : 2 ≤ b := by omega
  have hc : 2 ≤ c := by omega
  unfold hyper at h
  by_cases a3 : 3 ≤ a
  · left
    refine ⟨a3,?_⟩
    by_contra! h0
    have d := lower (k:=3) ha (by omega)
    have e := lower (k:=3) hb (by omega)
    have f := lower (k:=3) hc (by omega)
    simp only [Nat.cast_ofNat] at d e f
    linarith
  have d := lower (k:=2) ha (by omega)
  rw [Nat.cast_ofNat] at d
  have b3 : 3 ≤ b := by
    by_contra! h0
    have e := lower (k:=2) hb (by omega)
    rw [Nat.cast_ofNat] at e
    linarith [show 0 ≤ 1/(c:ℝ) by positivity]
  by_cases b4 : 4 ≤ b
  · right; left
    refine ⟨b4,?_⟩
    by_contra! h0
    have e := lower (k:=4) hb (by omega)
    have f := lower (k:=4) hc (by omega)
    simp only [Nat.cast_ofNat] at e f
    linarith
  right; right
  refine ⟨b3,?_⟩
  by_contra! h0
  have e := lower (k:=3) hb (by omega)
  have f := lower (k:=6) hc (by omega)
  simp only [Nat.cast_ofNat] at e f
  linarith

namespace Relation
variable (h : Relation U a b c X Y Z)
include h

theorem swap : Relation U b a c Y X Z :=
  ⟨h.pos,h.eb,h.ea,h.ec,by unfold hyper; rw [add_comm (1/(b:ℝ))]; exact h.hyp,
    h.hy,h.hx,h.hz,by have := h.sum; omega,h.xy.symm,h.yz,h.xz,h.fy,h.fx,h.fz⟩

theorem rot : Relation U b c a Y Z X :=
  ⟨h.pos,h.eb,h.ec,h.ea,by have e := h.hyp; unfold hyper at *; linarith,
    h.hy,h.hz,h.hx,by have := h.sum; omega,h.yz,h.xy.symm,h.xz.symm,h.fy,h.fz,h.fx⟩

end Relation

end Atlas
