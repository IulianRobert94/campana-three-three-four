/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import OrderBound.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Valuation estimates when the denominator is a unit. The active sign receives its own rate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace OrderBound
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

namespace Middle
variable {p : Nat.Primes} {B E r : PadicAlgCl p.val} {a b c d e x y l k : ℝ}
  {X Y : ℤ}

def target (s : Bool) (p : Nat.Primes) (X Y : ℤ) (c b e : ℝ) : ℝ :=
  weight s p X*b + weight (!s) p Y*e - γ p/2 - 2/3*c - 1.81*δ p

theorem flip (s : Bool) (c b e : ℝ) (p : Nat.Primes) (X Y : ℤ) :
    target s p X Y c b e = target (!s) p Y X c e b := by
  simp only [target,Bool.not_not,add_comm]

theorem rotate (s : Bool) (r : PadicAlgCl p.val) :
    orient (!s) (-r) = orient s r := by cases s <;> simp [orient]

private theorem marked
    (h : Side p B r 0 x l c a b d)
    (w : Side p E (-r) 0 y k c d e a)
    (hp : δ p = 0) (hx : x = ν p X)
    (ok : ν p X = 0 ∨ 3 ≤ ν p X) (hb : 0 < b) (s : Bool) :
    hex.Local p q (orient s r) (target s p X Y c b e) := by
  obtain ⟨ha,hc,hd,hb'⟩ := h.near (by linarith)
  have he := w.vb.unique (h.opposite (by linarith))
  have hl := h.rule.odd hp
  have v : JExact (r-1) b (b-1) := by apply h.minus_jet hc.ge <;> linarith [(marks p).2.1]
  have eq : b = ν p X := by linarith
  have big : 3 ≤ ν p X := ok.resolve_left (by linarith)
  rw [eq] at v
  unfold target
  rw [eq,hc,he,hp,mul_zero,add_zero,mul_zero,sub_zero,mul_zero,sub_zero]
  exact active s hp big v

private theorem quiet
    (h : Side p B r 0 x l c a b d)
    (hp : δ p = 0) (hx : x = ν p X)
    (ok : ν p X = 0 ∨ 3 ≤ ν p X)
    (lo : 0 ≤ c) (hi : c ≤ γ p)
    (hb : b = 0) (he : e = 0) (ord : d ≤ a) (s : Bool) :
    hex.Local p q (orient s r) (target s p X Y c b e) := by
  have dd : d = c := by
    rcases hi.eq_or_lt with hh|hh
    · linarith [h.other_le ord,(h.middle lo hi).2.2.1]
    · exact h.vd.unique (h.vr.sub_of_lt (three p).bound hh)
  have hl : l ≤ a-c := by
    rcases ok with t|t
    · linarith [h.rule.idle hp rfl (hx.trans t), h.mass]
    · linarith [h.rule.odd hp,h.mass]
  have v : JExact r c 0 := by
    apply h.jet le_rfl
    apply h.plus_jet lo <;> linarith
  simp only [target,hp,hb,he,mul_zero,add_zero,zero_sub,sub_zero]
  exact (unmarked_local lo v s).mono (by linarith)

theorem odd
    (h : Side p B r 0 x l c a b d)
    (w : Side p E (-r) 0 y k c d e a)
    (hp : δ p = 0) (hx : x = ν p X) (hy : y = ν p Y)
    (ok : ν p X = 0 ∨ 3 ≤ ν p X) (ok' : ν p Y = 0 ∨ 3 ≤ ν p Y)
    (lo : 0 ≤ c) (hi : c ≤ γ p) (s : Bool) :
    hex.Local p q (orient s r) (target s p X Y c b e) := by
  have z : Side p B (- -r) 0 x l c a b d := by rwa [neg_neg]
  by_cases hb : 0 < b
  · exact marked h w hp hx ok hb s
  by_cases he : 0 < e
  · rw [flip,← rotate]
    exact marked w z hp hy ok' he (!s)
  have vb := le_antisymm (le_of_not_gt hb) (h.middle lo hi).2.1
  have ve := le_antisymm (le_of_not_gt he) (w.middle lo hi).2.1
  rcases le_total d a with da|ad
  · exact quiet h hp hx ok lo hi vb ve da s
  rw [flip,← rotate]
  exact quiet w hp hy ok' lo hi ve vb ad (!s)

end Middle
end OrderBound
