/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Mordell.Boxes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Certified simple-root directions above 5. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Mordell
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {k : ℕ} {u v : ℤ}

theorem p5_m1_0 (w : Cut 5 k 85 (⟨1,0,-3,0⟩ : Form) (1) u v)
    (pr : (u:ZMod 5)^2-(-1)*(v:ZMod 5)^2 ≠ 0) : False := by
  have tab : ∀ i j : ZMod 5, (i^2-(-1)*j^2 ≠ 0) → (⟨1,0,-3,0⟩ : Form).value i j = 0 →
      (⟨1,0,-3,0⟩ : Form).co ((0:ℤ) : ZMod 5) i j ≠ 0 := by decide +kernel
  rcases tab _ _ pr w.residue with s0
  · have q := w.lift (r:= 0) (by decide +kernel) s0
    exact w.line q
      (a:= 0) (b:= 1)
      (by decide +kernel)

theorem p5_m1_1 (w : Cut 5 k 85 (⟨-1,0,3,0⟩ : Form) (1) u v)
    (pr : (v:ZMod 5)^2-(-1)*(u:ZMod 5)^2 ≠ 0) : False := by
  have tab : ∀ i j : ZMod 5, (j^2-(-1)*i^2 ≠ 0) → (⟨-1,0,3,0⟩ : Form).value i j = 0 →
      (⟨-1,0,3,0⟩ : Form).co ((0:ℤ) : ZMod 5) i j ≠ 0 := by decide +kernel
  rcases tab _ _ pr w.residue with s0
  · have q := w.lift (r:= 0) (by decide +kernel) s0
    exact w.line q
      (a:= 0) (b:= 1)
      (by decide +kernel)

theorem p5_m5_0 (w : Cut 5 k 85 (⟨-5,0,3,0⟩ : Form) (1) u v)
    (pr : (v:ZMod 5)^2-(-5)*(u:ZMod 5)^2 ≠ 0) : False := by
  have tab : ∀ i j : ZMod 5, (j^2-(-5)*i^2 ≠ 0) → (⟨-5,0,3,0⟩ : Form).value i j = 0 →
      (⟨-5,0,3,0⟩ : Form).co ((0:ℤ) : ZMod 5) i j ≠ 0 := by decide +kernel
  rcases tab _ _ pr w.residue with s0
  · have q := w.lift (r:= 0) (by decide +kernel) s0
    exact w.line q
      (a:= 0) (b:= 1)
      (by decide +kernel)

theorem p5_m5_1 (w : Cut 5 k 85 (⟨-40,0,24,0⟩ : Form) (64) u v)
    (pr : (v:ZMod 5)^2-(-5)*(u:ZMod 5)^2 ≠ 0) : False := by
  have tab : ∀ i j : ZMod 5, (j^2-(-5)*i^2 ≠ 0) → (⟨-40,0,24,0⟩ : Form).value i j = 0 →
      (⟨-40,0,24,0⟩ : Form).co ((0:ℤ) : ZMod 5) i j ≠ 0 := by decide +kernel
  rcases tab _ _ pr w.residue with s0
  · have q := w.lift (r:= 0) (by decide +kernel) s0
    exact w.line q
      (a:= 0) (b:= 1)
      (by decide +kernel)

theorem p5_d5_0 (w : Cut 5 k 85 (⟨20,60,12,4⟩ : Form) (-64) u v)
    (pr : (v:ZMod 5)^2-(5)*(u:ZMod 5)^2 ≠ 0) : False := by
  have tab : ∀ i j : ZMod 5, (j^2-(5)*i^2 ≠ 0) → (⟨20,60,12,4⟩ : Form).value i j = 0 →
      (⟨20,60,12,4⟩ : Form).co ((61558824035514045277953941405713736913041151504493:ℤ) : ZMod 5) i j ≠ 0 := by decide +kernel
  rcases tab _ _ pr w.residue with s0
  · have q := w.lift (r:= 61558824035514045277953941405713736913041151504493) (by decide +kernel) s0
    exact w.box q
      (a:= 9153714714811899983409536) (b:= -6584538907945736592794273) (c:= 9078372708025408904728385) (d:= 16603241769248447619831570) (I:=4) (J:=2)
      (by decide +kernel) (by decide +kernel)

theorem p5_d5_1 (w : Cut 5 k 85 (⟨80,120,48,8⟩ : Form) (-64) u v)
    (pr : (v:ZMod 5)^2-(5)*(u:ZMod 5)^2 ≠ 0) : False := by
  have tab : ∀ i j : ZMod 5, (j^2-(5)*i^2 ≠ 0) → (⟨80,120,48,8⟩ : Form).value i j = 0 →
      (⟨80,120,48,8⟩ : Form).co ((211758236813575084767080625169910490512847900390624:ℤ) : ZMod 5) i j ≠ 0 := by decide +kernel
  rcases tab _ _ pr w.residue with s0
  · have q := w.lift (r:= 211758236813575084767080625169910490512847900390624) (by decide +kernel) s0
    exact w.line q
      (a:= 1) (b:= -1)
      (by decide +kernel)

theorem p5_d5_2 (w : Cut 5 k 85 (⟨10,15,6,1⟩ : Form) (-1) u v)
    (pr : (v:ZMod 5)^2-(5)*(u:ZMod 5)^2 ≠ 0) : False := by
  have tab : ∀ i j : ZMod 5, (j^2-(5)*i^2 ≠ 0) → (⟨10,15,6,1⟩ : Form).value i j = 0 →
      (⟨10,15,6,1⟩ : Form).co ((211758236813575084767080625169910490512847900390624:ℤ) : ZMod 5) i j ≠ 0 := by decide +kernel
  rcases tab _ _ pr w.residue with s0
  · have q := w.lift (r:= 211758236813575084767080625169910490512847900390624) (by decide +kernel) s0
    exact w.line q
      (a:= 1) (b:= -1)
      (by decide +kernel)

theorem p5_sum1 (w : Cut 5 k 86 (⟨1,0,0,1⟩ : Form) (2) u v)
    (pr : (u:ZMod 5) ≠ 0 ∨ (v:ZMod 5) ≠ 0) : False := by
  have tab : ∀ i j : ZMod 5, (i ≠ 0 ∨ j ≠ 0) → (⟨1,0,0,1⟩ : Form).value i j = 0 →
      (⟨1,0,0,1⟩ : Form).co ((211758236813575084767080625169910490512847900390624:ℤ) : ZMod 5) i j ≠ 0 := by decide +kernel
  rcases tab _ _ pr w.residue with s0
  · have q := w.lift (r:= 211758236813575084767080625169910490512847900390624) (by decide +kernel) s0
    exact w.line q
      (a:= 1) (b:= -1)
      (by decide +kernel)

theorem p5_sum2 (w : Cut 5 k 86 (⟨2,0,0,1⟩ : Form) (1) u v)
    (pr : (u:ZMod 5) ≠ 0 ∨ (v:ZMod 5) ≠ 0) : False := by
  have tab : ∀ i j : ZMod 5, (i ≠ 0 ∨ j ≠ 0) → (⟨2,0,0,1⟩ : Form).value i j = 0 →
      (⟨2,0,0,1⟩ : Form).co ((205102584983144843282115718538725295136064903134408:ℤ) : ZMod 5) i j ≠ 0 := by decide +kernel
  rcases tab _ _ pr w.residue with s0
  · have q := w.lift (r:= 205102584983144843282115718538725295136064903134408) (by decide +kernel) s0
    exact w.box q
      (a:= 8880991606714281566685071) (b:= -8315550849893751477947138) (c:= 7852141844884378631544285) (d:= 16491779128710137699719145) (I:=8) (J:=6)
      (by decide +kernel) (by decide +kernel)

end Mordell
