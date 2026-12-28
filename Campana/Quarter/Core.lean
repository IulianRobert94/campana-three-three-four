/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Two signs on each of the square roots of the two branches. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Quarter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

structure Tier (rate m : ℝ) : Prop where
  low : 4 ≤ m
  level : rate = 1.092 ∨ (rate = 1.134 ∧ 5 ≤ m)
  discrete : m < 6 → m ≤ 5
def level : ℝ := 8/3

def paid (p : Nat.Primes) (t : PadicAlgCl p.val) (g : ℝ) : Prop :=
  ∃ x y, square.Local p level t x ∧ square.Local p level (-t) y ∧
    g ≤ (x+square.padMin t 1)+(y+square.padMin (-t) 1)

variable {X Y Z : ℤ} {p : Nat.Primes} {u t r : PadicAlgCl p.val} {c m k d a : ℝ}

theorem paid.mono (h : paid p t d) (e : c ≤ d) : paid p t c := by
  obtain ⟨x,y,hx,hy,hg⟩ := h
  exact ⟨x,y,hx,hy,e.trans hg⟩

theorem paid.flip (h : paid p t d) : paid p (-t) d := by
  obtain ⟨x,y,hx,hy,hg⟩ := h
  rw [paid,neg_neg]
  exact ⟨y,x,hy,hx,by linarith⟩

theorem pad_exact (h : VExact p.val t c) : square.padMin t 1 = min c 0 := by
  have v : VExact p.val (1 : PadicAlgCl p.val) 0 := VExact.one
  simp [padMin,h.padVal,v.padVal,Shape.n]

theorem idle (h : JExact t c (c-m)) (hm : 0 ≤ m)
    (e : d ≤ -δ p) (e' : d ≤ -m+|c|/2) :
    paid p t (2*d+2*min c 0) := by
  have v : square.vd p.val = δ p := rfl
  have w : square.wild p.val = δ p := rfl
  have h0 : d ≤ min (-square.vd p.val)
      (square.vd p.val-square.wild p.val-m+|c|/square.n) := by
    rw [v,w,sub_self,zero_sub,Shape.n]
    exact le_min e (by simpa using e')
  refine ⟨d,d,.inactive h hm h0,.inactive h.neg hm h0,?_⟩
  rw [pad_exact h.val,pad_exact h.neg.val]
  linarith

theorem twoNat (p : Nat.Primes) : VExact p.val ((2:ℕ) : PadicAlgCl p.val) (δ p) := by
  simpa only [Nat.cast_ofNat] using two p

theorem square_pull (h : JExact (1-u) a (a-k)) (l : δ p ≤ k)
    (e : t^2=(1-u)/2) :
    JExact t ((a-δ p)/2) ((a-δ p)/2-(k+δ p)) := by
  have h2 : JExact (2:PadicAlgCl p.val) (δ p) (δ p-k) := by
    have j := JBound.natCast (p:=p.val) 2
    rw [Nat.cast_ofNat] at j
    exact (j.exact (two p)).mono (by linarith)
  have f := h.div_loss h2
  rw [← e] at f
  simpa only [Nat.cast_ofNat,sub_sub] using f.of_pow (twoNat p)

end Quarter
