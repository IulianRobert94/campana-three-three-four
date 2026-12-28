/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import OrderBound.Middle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Explicit payment on the two branches at two. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace OrderBound
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

namespace Middle
variable {p : Nat.Primes} {B E r : PadicAlgCl p.val} {a b d e x y l k : ℝ} {X Y : ℤ}

private theorem equal_small (h : Side p B r 0 x l 0 a b d)
    (hp : δ p = 1) (u : b < 2) : a = b := by
  rcases h.gap with eq|eq
  · exact eq
  · linarith [min_le_right a b]

private theorem deep
    (h : Side p B r 0 x l 0 a b d)
    (w : Side p E (-r) 0 y k 0 d e a)
    (hp : δ p = 1) (ok : x = 4 ∨ 7 ≤ x)
    (hb : 1 < b) (s : Bool) :
    hex.Local p q (orient s r) (target s p X Y 0 b e) := by
  have two' : p.val = 2 := by simpa [δ] using hp
  have hg : γ p = 0 := by norm_num [γ,two']
  have he := w.vb.unique (h.opposite (by linarith))
  have hd := equal_small w hp (by linarith)
  have ha : 1 < a := by
    rcases h.gap with u|u
    · linarith
    · linarith [min_le_left a b]
  have hx : 7 ≤ x := ok.resolve_left (by linarith [h.mass])
  have hl := h.rule.even hp (.inl rfl)
  have lb : 7/4 ≤ b := by
    by_contra! e
    linarith [equal_small h hp (by linarith),h.mass]
  have f : (b ≤ 2 ∧ JExact r 0 (b-2)) ∨ (2 < b ∧ JExact (r-1) b (b-2)) := by
    rcases le_or_gt b 2 with sm|big
    · have le : b ≤ a := by
        rcases h.gap with u|u
        · linarith
        · linarith [min_le_left a b]
      refine .inl ⟨sm,h.jet (by linarith) ?_⟩
      apply h.plus_jet le_rfl <;> linarith
    · obtain ⟨aa,_,_,_⟩ := h.near (by linarith)
      refine .inr ⟨big,?_⟩
      apply h.minus_jet le_rfl <;> linarith
  apply (dyadic s two' lb f).mono
  rw [target,weight_two s hp,weight_two (!s) hp,he,hp,hg]
  cases s <;> norm_num [rate,fee] <;> linarith

theorem even
    (h : Side p B r 0 x l 0 a b d)
    (w : Side p E (-r) 0 y k 0 d e a)
    (hp : δ p = 1) (ok : x = 4 ∨ 7 ≤ x)
    (ok' : y = 4 ∨ 7 ≤ y) (s : Bool) :
    hex.Local p q (orient s r) (target s p X Y 0 b e) := by
  by_cases hb : 1 < b
  · exact deep h w hp ok hb s
  by_cases he : 1 < e
  · rw [flip,← rotate]
    exact deep w (by rwa [neg_neg]) hp ok' he (!s)
  have two' : p.val = 2 := by simpa [δ] using hp
  have hg : γ p = 0 := by norm_num [γ,two']
  have ha := equal_small h hp (by linarith)
  have hd := equal_small w hp (by linarith)
  have hl := h.rule.even hp (.inl rfl)
  have eq : b = 1 := by rcases ok with t|t <;> linarith [h.mass]
  have v : JExact r 0 (0-1) := by
    apply h.direct <;> norm_num <;> linarith
  have j : JExact (orient s r) 0 (0-1) := by cases s; exact v.neg; exact v
  apply Local.inactive j (by norm_num)
  rw [target,weight_two s hp,weight_two (!s) hp,hp,hg]
  cases s <;> norm_num [rate,vd,wild,n,two'] <;> linarith

end Middle
end OrderBound
