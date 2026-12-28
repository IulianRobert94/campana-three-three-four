/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Sort
public import Campana.Signature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! All primitive weak Campana relations in the hyperbolic range, with arbitrary signs and orderings. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Campana (FullAway)

variable {U a b c : ℕ} {X Y Z : ℤ}

private def bounded (U : ℕ) (X Y Z : ℤ) := max X.natAbs (max Y.natAbs Z.natAbs) < 2^29221 * U^360

private theorem weaken {x n m e f : ℕ} (h : x < 2^n * U^e) (hu : 1 ≤ U)
    (a : n ≤ m) (b : e ≤ f) : x < 2^m * U^f :=
  h.trans_le (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) a) (Nat.pow_le_pow_right hu b))

private theorem rot_back (h : bounded U Y Z X) : bounded U X Y Z := by
  unfold bounded at *
  rw [← max_assoc,max_comm _ X.natAbs] at h
  exact h

private theorem swap_back (h : bounded U Y X Z) : bounded U X Y Z := by
  unfold bounded at *
  rw [max_left_comm]
  exact h

namespace Relation
variable (h : Relation U a b c X Y Z)
include h

private theorem sorted (ab : a ≤ b) (bc : b ≤ c) : bounded U X Y Z := by
  have hn := neg_ne_zero.mpr h.hz
  have e : X+Y= -Z := by have := h.sum; omega
  have d : Y+X= -Z := by rw [add_comm,e]
  have cop : Y.natAbs.Coprime (-Z).natAbs := by rw [Int.natAbs_neg]; exact h.yz
  have fz : FullAway U c (-Z).natAbs := by rw [Int.natAbs_neg]; exact h.fz
  rcases minimal h.ea ab bc h.hyp with ⟨ha,hc⟩|⟨hb,hc⟩|⟨hb,hc⟩
  · have u := Campana.away h.pos h.hx h.hy hn e h.xy (h.fx.mono ha)
      (h.fy.mono (ha.trans ab)) (fz.mono hc)
    rw [Int.natAbs_neg] at u
    exact weaken u h.pos (by decide : 2210 ≤ 29221) (by decide : 150 ≤ 360)
  · have u := away245 h.pos h.hy h.hx hn d cop (h.fy.mono hb) (h.fx.mono h.ea) (fz.mono hc)
    rw [Int.natAbs_neg] at u
    exact swap_back (weaken u h.pos (by decide : 8594 ≤ 29221)
      (by decide : 131 ≤ 360))
  · have u := away237 h.pos h.hy h.hx hn d cop (h.fy.mono hb) (h.fx.mono h.ea) (fz.mono hc)
    rw [Int.natAbs_neg] at u
    exact swap_back u

private theorem ordered (ab : a ≤ b) : bounded U X Y Z := by
  rcases le_total b c with bc|cb
  · exact h.sorted ab bc
  rcases le_total a c with ac|ca
  · exact swap_back (rot_back (h.swap.rot.sorted ac cb))
  · exact rot_back (rot_back (h.rot.rot.sorted ca ab))

theorem cutoff : max X.natAbs (max Y.natAbs Z.natAbs) < 2^29221 * U^360 := by
  rcases le_total a b with ab|ba
  · exact h.ordered ab
  · exact swap_back (h.swap.ordered ba)

end Relation

/-- A uniform height bound with arbitrary prime exceptions supported on U. -/
theorem outside (hu : 1 ≤ U) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hyp : 1/(a:ℝ) + 1/(b:ℝ) + 1/(c:ℝ) < 1)
    (hx : X≠0) (hy : Y≠0) (hz : Z≠0) (sum : X+Y=Z) (cop : X.natAbs.Coprime Y.natAbs)
    (fx : FullAway U a X.natAbs) (fy : FullAway U b Y.natAbs) (fz : FullAway U c Z.natAbs) :
    max X.natAbs (max Y.natAbs Z.natAbs) < 2^29221 * U^360 := by
  have xz : X.natAbs.Coprime Z.natAbs := by
    change Int.gcd X Z = 1
    rw [← sum,add_comm,Int.gcd_add_self_right]
    exact cop
  have yz : Y.natAbs.Coprime Z.natAbs := by
    change Int.gcd Y Z = 1
    rw [← sum,Int.gcd_add_self_right]
    exact cop.symm
  have r : Relation U a b c X Y (-Z) :=
    ⟨hu,ha,hb,hc,hyp,hx,hy,neg_ne_zero.mpr hz,by rw [sum,add_neg_cancel],cop,
      by rw [Int.natAbs_neg]; exact xz,by rw [Int.natAbs_neg]; exact yz,
      fx,fy,by rw [Int.natAbs_neg]; exact fz⟩
  simpa only [Int.natAbs_neg] using r.cutoff

/-- An explicit absolute bound, irrespective of how large the requested multiplicities are. -/
theorem hyperbolic (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hyp : 1/(a:ℝ) + 1/(b:ℝ) + 1/(c:ℝ) < 1)
    (hx : X≠0) (hy : Y≠0) (hz : Z≠0) (sum : X+Y=Z) (cop : X.natAbs.Coprime Y.natAbs)
    (fx : IsKFull a X.natAbs) (fy : IsKFull b Y.natAbs) (fz : IsKFull c Z.natAbs) :
    max X.natAbs (max Y.natAbs Z.natAbs) < 2^29221 := by
  simpa only [one_pow,mul_one] using outside (U:=1) le_rfl ha hb hc hyp hx hy hz sum cop
    (.of_full fx) (.of_full fy) (.of_full fz)

end Atlas
