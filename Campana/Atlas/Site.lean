/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Orders of the factored coordinates and Bézout control of their common scalar. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

structure Site (s : Spec) (m : Chart) (p : Nat.Primes) (X Y Z : ℤ)
    (w t c : PadicAlgCl p.val) (v i j f g h q a b d e y : ℝ) : Prop
    extends Point s m X Y Z w t c where
  rel : Data X Y Z
  integral : VBound p.val t 0
  vt : VExact p.val t v
  vi : VExact p.val (t-1) i
  vj : VExact p.val (t+1) j
  vf : VExact p.val (m.F.value w (t^2)) f
  vg : VExact p.val (m.G.value w (t^2)) g
  vh : VExact p.val (m.H.value w (t^2)) h
  vq : VExact p.val (m.Q.value w (t^2)) q
  va : VExact p.val (m.a.ev w) a
  vb : VExact p.val (m.b.ev w) b
  vd : VExact p.val (m.c.ev w) d
  ve : VExact p.val (m.e.ev w) e
  vy : VExact p.val c y
  co : 0 ≤ a ∧ a ≤ s.fee p ∧ 0 ≤ b ∧ b ≤ s.fee p ∧ 0 ≤ d ∧ d ≤ s.fee p ∧
       0 ≤ e ∧ e ≤ s.fee p

variable {s : Spec} {m : Chart} {r : Cover} {X Y Z : ℤ} {p : Nat.Primes} {w t c : PadicAlgCl p.val}
  {v i j f g h q a b d e y : ℝ}

theorem Point.values (a0 : Data X Y Z) (u : Point s m X Y Z w t c) (ht : VBound p.val t 0) :
    ∃ v i j f g h q a b d e y : ℝ, Site s m p X Y Z w t c v i j f g h q a b d e y := by
  obtain ⟨ta,ti,tj,tf,tg,th,tq⟩ := u.factors a0
  obtain ⟨_,vt⟩ := VExact.exists (p:=p.val) ta
  obtain ⟨_,vi⟩ := VExact.exists (p:=p.val) ti
  obtain ⟨_,vj⟩ := VExact.exists (p:=p.val) tj
  obtain ⟨_,vf⟩ := VExact.exists (p:=p.val) tf
  obtain ⟨_,vg⟩ := VExact.exists (p:=p.val) tg
  obtain ⟨_,vh⟩ := VExact.exists (p:=p.val) th
  obtain ⟨_,vq⟩ := VExact.exists (p:=p.val) tq
  obtain ⟨_,va,aa,ab⟩ := u.ok.alpha.order u.shape u.root
  obtain ⟨_,vb,ba,bb⟩ := u.ok.beta.order u.shape u.root
  obtain ⟨_,vd,da,db⟩ := u.ok.gamma.order u.shape u.root
  obtain ⟨_,ve,ea,eb⟩ := u.ok.delta.order u.shape u.root
  obtain ⟨_,vy⟩ := VExact.exists (p:=p.val) u.ne
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,u,a0,ht,vt,vi,vj,vf,vg,vh,vq,va,vb,vd,ve,vy,
    aa,ab,ba,bb,da,db,ea,eb⟩

namespace Site
variable (u : Site s m p X Y Z w t c v i j f g h q a b d e y)
include u

theorem first_order : a+(i+j)+(m.i*(2*v)+s.k*f) = y+ν p X := by
  have t0 := (u.va.mul (u.vi.mul u.vj)).mul (((u.vt.pow 2).pow m.i).mul (u.vf.pow s.k))
  rw [← u.ok.factorA u.root,u.first,Nat.cast_ofNat] at t0
  exact t0.unique (u.vy.mul (exact_int p u.rel.hx).val)

theorem second_order : b+2*q = y+ν p Y := by
  have t0 := u.vb.mul (u.vq.pow 2)
  rw [← u.ok.factorB u.root,u.second u.rel,Nat.cast_ofNat] at t0
  exact t0.unique (u.vy.mul (exact_int p u.rel.hy).val.neg)

theorem last_order : d+m.o*(2*v)+(s.l*g+s.j*h) = y+ν p Z := by
  have t0 := (u.vd.mul ((u.vt.pow 2).pow m.o)).mul ((u.vg.pow s.l).mul (u.vh.pow s.j))
  rw [← u.ok.factorC u.root,u.last,Nat.cast_ofNat] at t0
  exact t0.unique (u.vy.mul (exact_int p u.rel.hz).val.neg)

theorem det_order : VExact p.val (m.det w t)
    (v+(e+(s.k-1:ℝ)*f+(s.l-1:ℝ)*g+((s.j-1:ℝ)*h+q))) := by
  obtain ⟨hk,hl,hj,_⟩ := u.shape.ord
  rw [u.ok.factorDet u.root]
  simpa only [Nat.cast_sub (show 1 ≤ s.k by omega),Nat.cast_sub (show 1 ≤ s.l by omega),
    Nat.cast_sub hj,Nat.cast_one] using u.vt.mul
      (((u.ve.mul (u.vf.pow (s.k-1))).mul (u.vg.pow (s.l-1))).mul ((u.vh.pow (s.j-1)).mul u.vq))

theorem common : 0 ≤ y ∧ y ≤ s.fee p := by
  have wi := u.root.integral
  have ti := Campana.vsq u.integral
  constructor
  · rcases u.rel.primitive p with ha|hc
    · have hA := m.A.integral wi ti
      rw [u.first] at hA
      linarith [(u.vy.mul (exact_int p u.rel.hx).val).bound_iff.mp hA]
    · have hC := m.C.integral wi ti
      rw [u.last] at hC
      linarith [(u.vy.mul (exact_int p u.rel.hz).val.neg).bound_iff.mp hC]
  · apply (u.shape.dval p).bound_iff.mp
    rw [← u.ok.restore u.root (t^2),u.first,u.last]
    apply VBound.add
    · exact ((m.U.integral wi ti).mul (u.vy.bound.mul (JBound.intCast X).val)).mono (by linarith)
    · exact ((m.V.integral wi ti).mul (u.vy.bound.mul (JBound.intCast Z).val.neg)).mono (by linarith)

theorem units : 0 ≤ v ∧ 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ f ∧ 0 ≤ g ∧ 0 ≤ h ∧ 0 ≤ q := by
  have wi := u.root.integral
  have ti := Campana.vsq u.integral
  exact ⟨u.vt.bound_iff.mp u.integral,u.vi.bound_iff.mp (u.integral.sub VExact.one.bound),
    u.vj.bound_iff.mp (u.integral.add VExact.one.bound),
    u.vf.bound_iff.mp (m.F.integral wi ti),u.vg.bound_iff.mp (m.G.integral wi ti),
    u.vh.bound_iff.mp (m.H.integral wi ti),u.vq.bound_iff.mp (m.Q.integral wi ti)⟩

end Site

end Atlas
