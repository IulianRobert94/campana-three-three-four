/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Separation
import all FixedGap.Packet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The quartic coordinate correction keeps one twelfth of the denominator. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Limits
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Real
variable {X Y Z : ℤ} {p : Nat.Primes} {M : ℝ}

def reserve (Z : ℤ) (p : Nat.Primes) : ℝ := δ p/2 - ν p Z/12

theorem upper_pad {u r : PadicAlgCl p.val} (s : Data X Y Z) (h : Lift X Y Z u)
    (f : Fiber (coeff u) r) :
    pad (padVal r) ≤ reserve Z p := by
  obtain ⟨x,y,l,k,mass,rx,ry,jb,je⟩ := h.controls (p:=p) s
  obtain ⟨a,d,b,w⟩ := sides (coeff_sum u) f rx ry jb je
  unfold reserve
  rcases s.primitive p with z|z
  · rcases lt_or_ge (padVal r) 0 with l|l
    · have ex := (b.leftPole l).2.2.2
      have ey := (w.leftPole l).2.2.2
      exact (min_le_left _ _).trans (by linarith only [ex,ey,z,mass])
    rcases lt_or_ge (γ p) (padVal r) with g|g
    · have ex := (b.rightPole g).2.2.2
      have ey := (w.rightPole g).2.2.2
      exact (min_le_right _ _).trans (by linarith only [ex,ey,z,mass,(marks p).2.1])
    have ex := (b.middle l g).2.2.2
    have ey := (w.middle l g).2.2.2
    exact (pad_nonpos _).trans (by linarith only [ex,ey,z,mass])
  exact (pad_nonpos _).trans (by linarith only [z,(marks p).1])

theorem upper_scaled {u : Qbar} {r : Fin 4 → Qbar} {a : Idx → Qbar}
    (s : Data X Y Z) (h : Lift X Y Z u) (f : Four (coeff u) r)
    (ha : ∀ i, a i^4 = signed r i) (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val)
    (i : Idx) :
    hex.padMin (σ (a i)) (σ (a i / signed r i)) ≤ reserve Z p := by
  rw [map_div₀,FixedGap.val_pad (by rw [← map_pow,ha] : σ (a i)^4 = σ (signed r i))
    ((map_ne_zero σ).mpr (f.signed_ne i))]
  have vv := vExact_padVal ((map_ne_zero σ).mpr (f.fiber i.2).nonzero)
  have w := (f.fiber i.2).map σ
  rw [map_coeff] at w
  have t := upper_pad s (h.map σ) w
  unfold signed
  split
  · exact t
  · rw [map_neg,vv.neg.padVal]; exact t

end Limits
