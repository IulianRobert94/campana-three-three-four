/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Local.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Peeling finitely many digits of the e-th power bounds the logarithmic derivative of a uniformizer. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LocalJet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open NumberField OAI.NumberTheory.Transcendence.Arith
open Campana (Taylor)

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {σ : K →+* PadicAlgCl p.val}
variable {J : Jet p.val} {M : ℕ}
variable {x z : K} {n : ℕ}

theorem precision (σ : K →+* PadicAlgCl p.val) (hk : M*ram σ ≤ n) :
    (M:ℝ) ≤ level σ n := by
  rw [level,le_div_iff₀ (ram_real σ)]
  exact_mod_cast hk

variable {u : PadicAlgCl p.val}

private theorem peel (h : Bounded σ J M) (v : VExact p.val (σ z) (1/(ram σ:ℝ)))
    (r : ℕ) (hk : M*ram σ ≤ n+r) (b : VBound p.val (σ x) (level σ n))
    (a : Charge σ n u) (f : Taylor J (σ x) ((u:ℂ_[p.val])*slope J σ z) 0 0) :
    VBound p.val (slope J σ z) (-loss σ) := by
  induction r generalizing n x u with
  | zero =>
    rw [add_zero] at hk
    have d := h.deep (b.mono (precision σ hk))
    have y := f.err
    rw [sub_zero] at y
    obtain ⟨k,w,l,_⟩ := a.ord
    apply w.coe.cancel_left
    apply ((d.sub y).mono (by linarith)).congr
    ring
  | succ r ih =>
    have e : M*ram σ ≤ n+1+r := by omega
    rcases advance b with g|g
    · exact ih e g a.skip f
    obtain ⟨d,w,y,k⟩ := h.step v g
    apply ih e y (a.update w)
    rw [map_sub]
    convert f.sub k using 1
    simp only [PadicComplex.coe_eq,map_sub,sub_mul]

theorem slope_bound (v : VExact p.val (σ z) (1/(ram σ:ℝ))) (J : Jet p.val) :
    VBound p.val (slope J σ z) (-loss σ) := by
  obtain ⟨M,h⟩ := bounded σ J
  have b : VBound p.val (σ (z^(ram σ))) (level σ (ram σ)) := by
    rw [map_pow,level_ram]
    have w := (v.pow (ram σ)).bound
    rw [show (ram σ:ℝ)*(1/(ram σ:ℝ))=1 by have := ram_real σ; field_simp] at w
    exact w
  apply peel h v (M*ram σ) (by omega) b (Charge.init v)
  rw [map_pow]
  exact gen_jet J v _

end LocalJet
