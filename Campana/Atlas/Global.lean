/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Arch
public import Campana.Atlas.Frame
import OAI.NumberTheory.Beal.Cyclic.Shape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The cyclic inequality on a single fibre. The degree cancels before the final height estimate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Real
open LocalJet (Mode)

variable {r : Cover} {X Y Z : ℤ}

private theorem spectral_expense (A : Mode) :
    A.geo.delta + max 0 (log 864+budget A.q) + 3.1*(log 2+log 3) ≤ 18*log 2 := by
  unfold delta budget
  rw [max_def]
  split_ifs <;> cases A <;> norm_num [Mode.geo,Mode.q,Shape.e] <;> beal_num

theorem global_ledger (hr : Good r) {M U : ℕ} {A : Mode} (fit : Suitable A r.s)
    (s : Data X Y Z) (mask : Mask r.s M) (reg : ∀ p, Orders r.s p X Y Z ∨ 1 ≤ ν p U)
    (hi : Z.natAbs ≤ X.natAbs)
    (h : 9 ≤ archCost A r.s X) :
    (A.rate*log X.natAbs-(A.rate+A.scale)*log r.s.D)/r.s.deg ≤
      archCost A r.s X + 18*log 2 + (log M+log U) := by
  have x : (X:Qbar) ≠ 0 := by exact_mod_cast s.hx
  have z : (Z:Qbar) ≠ 0 := by exact_mod_cast s.hz
  obtain ⟨w,hw⟩ := r.s.g.exists_root Qbar
  obtain ⟨t,f⟩ := hr.fibre hw x z
  choose c a using fun i => point_of_eq hr.shape hr.front s hw (f.over i)
  choose b e using fun i => IsAlgClosed.exists_pow_nat_eq (c i)⁻¹ hr.shape.positive
  have g i : c i * b i^(2*r.s.n)=1 := by rw [e,mul_inv_cancel₀ (a i).ne]
  obtain ⟨u,hu⟩ := A.geo.exists_root Qbar
  obtain ⟨R,hcard,stable,avoid,mem⟩ := f.frame s u
  have inside i : (t i*b i)/b i ∈ R := by
    rw [mul_div_cancel_right₀ _ (scale_ne hr.shape (g i))]
    exact mem i
  have y := finite_sum A r.s M U X
  let _ : Nonempty (Fin (2*r.s.n)) := ⟨⟨0,hr.shape.positive⟩⟩
  have ge := Brocard.spectral_input A.geo u R (fun i => t i*b i) b A.q
    (archCost A r.s X) (finiteGain A r.s M U X) (fun _ => 0)
    hu stable avoid inside A.one_lt y.fin HasPrimeSum.zero.fin
    (fun i σ => arch A hr s (a i) (g i) hi σ) (packet fit s mask reg f a g)
    (by rw [HasPrimeSum.zero.eq]; linarith only [h])
  have rc : 0 < R.card := Finset.card_pos.mpr ⟨_,mem ⟨0,hr.shape.positive⟩⟩
  have up : log ((A.geo.n:ℝ)*R.card/2) ≤ log 864 := by
    apply log_le_log
    · have hp := A.geo.n_pos
      positivity
    · have k : (R.card:ℝ) ≤ 576 := by exact_mod_cast hcard
      cases A <;> norm_num [Mode.geo,Shape.n] <;> linarith
  have cmp := max_le_max (le_refl (0:ℝ)) (add_le_add_left up (budget A.q))
  rw [y.eq] at ge
  linarith only [ge,cmp,spectral_expense A]

end Atlas
