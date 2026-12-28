/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Row
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Certificate format for a factored polynomial identity, its Wronskian and its two affine charts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

structure Spec where
  g : Six
  D : ℕ
  k : ℕ
  l : ℕ
  j : ℕ
  n : ℕ
  weight : ℕ
  bits : ℕ

structure Chart where
  i : ℕ
  o : ℕ
  a : Six
  b : Six
  c : Six
  e : Six
  F : Row
  G : Row
  H : Row
  Q : Row
  A : Row
  B : Row
  C : Row
  U : Row
  V : Row
  invJ : Six
  invA : Six
  invB : Six
  invC : Six
  invE : Six
  invF : Six

structure Cover where
  s : Spec
  front : Chart
  back : Chart
  test : ℤ
  invTop : Six
  invTest : Six

namespace Chart

def facA (m : Chart) (s : Spec) : Row :=
  ((Row.scalar m.a).times s.g Row.minusOne).times s.g
    ((Row.variableRow.raised s.g m.i).times s.g (m.F.raised s.g s.k))
def facB (m : Chart) (s : Spec) : Row :=
  (Row.scalar m.b).times s.g (m.Q.raised s.g 2)
def facC (m : Chart) (s : Spec) : Row :=
  ((Row.scalar m.c).times s.g (Row.variableRow.raised s.g m.o)).times s.g
    ((m.G.raised s.g s.l).times s.g (m.H.raised s.g s.j))
def wr (m : Chart) (s : Spec) : Row :=
  (((m.A.rd.times s.g m.C).minus (m.A.times s.g m.C.rd))).byInt 2
def facWr (m : Chart) (s : Spec) : Row :=
  (((Row.scalar m.e).times s.g (m.F.raised s.g (s.k-1))).times s.g
     (m.G.raised s.g (s.l-1))).times s.g ((m.H.raised s.g (s.j-1)).times s.g m.Q)
def bez (m : Chart) (s : Spec) : Row :=
  (m.U.times s.g m.A).plus (m.V.times s.g m.C)

end Chart

def Spec.divBy (s : Spec) (a b : Six) := Six.mul s.g a b = Six.ofInt s.D

structure ShapeOK (s : Spec) : Prop where
  deg : 1 ≤ s.n ∧ s.n ≤ 24
  den : 0 < s.D ∧ 2 ∣ s.D
  small : s.g.size 1 ≤ 64
  logD : s.D ≤ 2^s.bits
  ord : 3 ≤ s.k ∧ 3 ≤ s.l ∧ 1 ≤ s.j ∧ s.j ≤ s.l

structure Valid (s : Spec) (m : Chart) : Prop where
  branch : m.i + m.o = 1 ∧ (m.i = 1 → 4 ≤ s.k) ∧ (m.o = 1 → 4 ≤ s.l)
  ma : m.A.same (m.facA s) = true
  mb : m.B.same (m.facB s) = true
  mc : m.C.same (m.facC s) = true
  sum : (m.A.plus m.C).same m.B = true
  wr : (m.wr s).same (m.facWr s) = true
  bez : (m.bez s).same (Row.constZ s.D) = true
  mass : m.U.weight 64 + m.V.weight 64 ≤ 2^s.weight
  jac : s.divBy s.g.jac m.invJ
  alpha : s.divBy m.a m.invA
  beta : s.divBy m.b m.invB
  gamma : s.divBy m.c m.invC
  delta : s.divBy m.e m.invE
  one : s.divBy (m.F.atInt 1) m.invF

def Row.flip (x : Row) (n : ℕ) : Row :=
  (x ++ List.replicate (n+1-x.length) (Six.ofInt 0)).reverse

def Row.lastAt (x : Row) (n : ℕ) : Six := x[n]?.getD (Six.ofInt 0)

structure Good (r : Cover) : Prop where
  shape : ShapeOK r.s
  front : Valid r.s r.front
  back : Valid r.s r.back
  degrees : (r.front.A.length = r.s.n+1 ∧ r.front.C.length = r.s.n) ∨
    (r.front.A.length = r.s.n ∧ r.front.C.length = r.s.n+1)
  top : r.s.divBy ((r.front.A.lastAt r.s.n).add (r.front.C.lastAt r.s.n)) r.invTop
  test : r.s.divBy (r.front.A.atInt (r.test^2)) r.invTest
  revA : (r.front.A.flip r.s.n).same r.back.A = true
  revC : (r.front.C.flip r.s.n).same r.back.C = true

end Atlas
