/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Reserve
import all FixedGap.Packet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The adverse correction at a deep pole is at most one half of the valuation of three. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Limits
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Real
variable {X Y Z : ℤ} {p : Nat.Primes} {M : ℝ}

private theorem far {r : PadicAlgCl p.val} {c : ℝ} (h : JExact r c (c-3))
    (u : 9 ≤ |c|) : hex.Local p q r (-γ p/2) := by
  apply Local.inactive h (by norm_num)
  by_cases a : p.val = 3 <;> norm_num [Shape.vd,Shape.wild,Shape.n,γ,a] <;> linarith

private theorem pole {r u : PadicAlgCl p.val} (s : Data X Y Z) (h : Lift X Y Z u)
    (f : Fiber (coeff u) r) (hz : 145 ≤ ν p Z) :
    reserve Z p-γ p/2 ≤ pad (padVal r) ∧ JExact r (padVal r) (padVal r-3) ∧
      9 ≤ |padVal r| := by
  have two := (two p).two_le
  have three := (marks p).2.1
  have three_hi : γ p ≤ 1 := by unfold γ; split <;> norm_num
  have x0 := (s.primitive p).resolve_right (by linarith)
  obtain ⟨x,y,l,k,mass,rx,ry,jb,je⟩ := h.controls (p:=p) s
  obtain ⟨a,d,b,w⟩ := sides (coeff_sum u) f rx ry jb je
  have low : x+y = 6*δ p-ν p Z := by linarith
  have cap := rx.coarse
  rcases lt_or_ge (padVal r) 0 with c|c
  · obtain ⟨ha,hb,hd,hx⟩ := b.leftPole c
    obtain ⟨_,_,_,hy⟩ := w.leftPole c
    have e : ν p Z = 6*δ p-2*padVal r := by linarith only [low,hx,hy]
    refine ⟨?_,?_,?_⟩
    · rw [pad,min_eq_left (by linarith),reserve]; linarith
    · apply b.direct <;> first | rw [min_eq_left c.le]; linarith | linarith
    · rw [abs_of_neg c]; linarith
  have hi : γ p < padVal r := by
    by_contra! h0
    linarith only [low,hz,two,(b.middle c h0).2.2.2,(w.middle c h0).2.2.2]
  obtain ⟨ha,hb,hd,hx⟩ := b.rightPole hi
  obtain ⟨_,_,_,hy⟩ := w.rightPole hi
  have e : ν p Z = 6*δ p+6*(padVal r-γ p) := by linarith only [low,hx,hy]
  refine ⟨?_,?_,?_⟩
  · rw [pad,min_eq_right (by linarith),reserve]; linarith
  · apply b.direct <;> first | rw [min_eq_right c]; linarith | linarith
  · rw [abs_of_nonneg c]; linarith

theorem deep_pole {u : Qbar} {r : Fin 4 → Qbar} {a : Idx → Qbar}
    (s : Data X Y Z) (h : Lift X Y Z u) (f : Four (coeff u) r)
    (ha : ∀ i, a i^4 = signed r i) (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val)
    (hz : 145 ≤ ν p Z) (i : Idx) :
    hex.Local p q (σ (a i) / σ (a i/signed r i)) (-γ p/2) ∧
      reserve Z p - γ p/2 ≤ hex.padMin (σ (a i)) (σ (a i/signed r i)) := by
  have t := (f.fiber i.2).map σ
  rw [map_coeff] at t
  obtain ⟨e,j,g⟩ := pole s (h.map σ) t hz
  constructor
  · rw [← map_div₀,ratio (ha i) (f.signed_ne i)]
    unfold signed
    split
    · exact far j g
    · rw [map_neg]; exact far j.neg g
  rw [map_div₀,FixedGap.val_pad (by rw [← map_pow,ha] : σ (a i)^4 = σ (signed r i))
    ((map_ne_zero σ).mpr (f.signed_ne i))]
  unfold signed
  split
  · exact e
  · rw [map_neg,j.neg.val.padVal]; exact e

end Limits
