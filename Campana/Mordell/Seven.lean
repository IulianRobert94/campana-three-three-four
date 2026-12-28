/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Mordell.Boxes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Certified simple-root directions above 7. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Mordell
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {k : ℕ} {u v : ℤ}

theorem p7_m1_0 (w : Cut 7 k 85 (⟨1,0,-3,0⟩ : Form) (1) u v)
    (pr : (u:ZMod 7)^2-(-1)*(v:ZMod 7)^2 ≠ 0) : False := by
  have tab : ∀ i j : ZMod 7, (i^2-(-1)*j^2 ≠ 0) → (⟨1,0,-3,0⟩ : Form).value i j = 0 →
      (⟨1,0,-3,0⟩ : Form).co ((0:ℤ) : ZMod 7) i j ≠ 0 := by decide +kernel
  rcases tab _ _ pr w.residue with s0
  · have q := w.lift (r:= 0) (by decide +kernel) s0
    exact w.line q
      (a:= 0) (b:= 1)
      (by decide +kernel)

theorem p7_m1_1 (w : Cut 7 k 85 (⟨-1,0,3,0⟩ : Form) (1) u v)
    (pr : (v:ZMod 7)^2-(-1)*(u:ZMod 7)^2 ≠ 0) : False := by
  have tab : ∀ i j : ZMod 7, (j^2-(-1)*i^2 ≠ 0) → (⟨-1,0,3,0⟩ : Form).value i j = 0 →
      (⟨-1,0,3,0⟩ : Form).co ((0:ℤ) : ZMod 7) i j ≠ 0 := by decide +kernel
  rcases tab _ _ pr w.residue with s0
  · have q := w.lift (r:= 0) (by decide +kernel) s0
    exact w.line q
      (a:= 0) (b:= 1)
      (by decide +kernel)

theorem p7_m7_0 (w : Cut 7 k 85 (⟨-7,0,3,0⟩ : Form) (1) u v)
    (pr : (v:ZMod 7)^2-(-7)*(u:ZMod 7)^2 ≠ 0) : False := by
  have tab : ∀ i j : ZMod 7, (j^2-(-7)*i^2 ≠ 0) → (⟨-7,0,3,0⟩ : Form).value i j = 0 →
      (⟨-7,0,3,0⟩ : Form).co ((0:ℤ) : ZMod 7) i j ≠ 0 := by decide +kernel
  rcases tab _ _ pr w.residue with s0
  · have q := w.lift (r:= 0) (by decide +kernel) s0
    exact w.line q
      (a:= 0) (b:= 1)
      (by decide +kernel)

theorem p7_m7_1 (w : Cut 7 k 85 (⟨-7,-21,3,1⟩ : Form) (8) u v)
    (pr : (v:ZMod 7)^2-(-7)*(u:ZMod 7)^2 ≠ 0) : False := by
  have tab : ∀ i j : ZMod 7, (j^2-(-7)*i^2 ≠ 0) → (⟨-7,-21,3,1⟩ : Form).value i j = 0 →
      (⟨-7,-21,3,1⟩ : Form).co ((6573503679335565011539275104946412284184570553832694054407448:ℤ) : ZMod 7) i j ≠ 0 := by decide +kernel
  rcases tab _ _ pr w.residue with s0
  · have q := w.lift (r:= 6573503679335565011539275104946412284184570553832694054407448) (by decide +kernel) s0
    exact w.pin q
      (a:= 402629589671387835309247440565) (b:= -863541987964037449318215066889) (c:= 6653032524932433737419744207224) (d:= 3195253352750350576699935428101)
      (by decide +kernel)

theorem p7_m7_2 (w : Cut 7 k 85 (⟨-7,-63,3,3⟩ : Form) (64) u v)
    (pr : (v:ZMod 7)^2-(-7)*(u:ZMod 7)^2 ≠ 0) : False := by
  have tab : ∀ i j : ZMod 7, (j^2-(-7)*i^2 ≠ 0) → (⟨-7,-63,3,3⟩ : Form).value i j = 0 →
      (⟨-7,-63,3,3⟩ : Form).co ((154028420309739322718698722277126879966098415941537347571712:ℤ) : ZMod 7) i j ≠ 0 := by decide +kernel
  rcases tab _ _ pr w.residue with s0
  · have q := w.lift (r:= 154028420309739322718698722277126879966098415941537347571712) (by decide +kernel) s0
    exact w.pin q
      (a:= 633085788817712642313731253727) (b:= -977432569867838698923258508533) (c:= 4991598753518321151222061902194) (d:= 3400368985541838719619395015737)
      (by decide +kernel)

theorem p7_m7_3 (w : Cut 7 k 85 (⟨-42,-42,18,2⟩ : Form) (64) u v)
    (pr : (v:ZMod 7)^2-(-7)*(u:ZMod 7)^2 ≠ 0) : False := by
  have tab : ∀ i j : ZMod 7, (j^2-(-7)*i^2 ≠ 0) → (⟨-42,-42,18,2⟩ : Form).value i j = 0 →
      (⟨-42,-42,18,2⟩ : Form).co ((5986783262200667269027434376361371026418550516492412566812632:ℤ) : ZMod 7) i j ≠ 0 := by decide +kernel
  rcases tab _ _ pr w.residue with s0
  · have q := w.lift (r:= 5986783262200667269027434376361371026418550516492412566812632) (by decide +kernel) s0
    exact w.pin q
      (a:= -115228099573162403502241906581) (b:= -920487278915938074120736787711) (c:= 7516775179237546235860282715735) (d:= -977023385279736124902559287736)
      (by decide +kernel)

theorem p7_m7_4 (w : Cut 7 k 85 (⟨-56,0,24,0⟩ : Form) (64) u v)
    (pr : (v:ZMod 7)^2-(-7)*(u:ZMod 7)^2 ≠ 0) : False := by
  have tab : ∀ i j : ZMod 7, (j^2-(-7)*i^2 ≠ 0) → (⟨-56,0,24,0⟩ : Form).value i j = 0 →
      (⟨-56,0,24,0⟩ : Form).co ((0:ℤ) : ZMod 7) i j ≠ 0 := by decide +kernel
  rcases tab _ _ pr w.residue with s0
  · have q := w.lift (r:= 0) (by decide +kernel) s0
    exact w.line q
      (a:= 0) (b:= 1)
      (by decide +kernel)

theorem p7_d7_0 (w : Cut 7 k 85 (⟨42,126,18,6⟩ : Form) (-216) u v)
    (pr : (v:ZMod 7)^2-(7)*(u:ZMod 7)^2 ≠ 0) : False := by
  have tab : ∀ i j : ZMod 7, (j^2-(7)*i^2 ≠ 0) → (⟨42,126,18,6⟩ : Form).value i j = 0 →
      (⟨42,126,18,6⟩ : Form).co ((6963087466578203402034759111293030716577060538960642202000714:ℤ) : ZMod 7) i j ≠ 0 := by decide +kernel
  rcases tab _ _ pr w.residue with s0
  · have q := w.lift (r:= 6963087466578203402034759111293030716577060538960642202000714) (by decide +kernel) s0
    exact w.pin q
      (a:= -85795899522962484695356143791) (b:= 1868542237023962282927977450865) (c:= -3720573582083430022655171866674) (d:= -928104900675501320710639590401)
      (by decide +kernel)

theorem p7_d7_1 (w : Cut 7 k 85 (⟨154,210,66,10⟩ : Form) (-216) u v)
    (pr : (v:ZMod 7)^2-(7)*(u:ZMod 7)^2 ≠ 0) : False := by
  have tab : ∀ i j : ZMod 7, (j^2-(7)*i^2 ≠ 0) → (⟨154,210,66,10⟩ : Form).value i j = 0 →
      (⟨154,210,66,10⟩ : Form).co ((7031676478883553279994550741476882515263791803223057265323200:ℤ) : ZMod 7) i j ≠ 0 := by decide +kernel
  rcases tab _ _ pr w.residue with s0
  · have q := w.lift (r:= 7031676478883553279994550741476882515263791803223057265323200) (by decide +kernel) s0
    exact w.line q
      (a:= 1) (b:= -1)
      (by decide +kernel)

theorem p7_d7_2 (w : Cut 7 k 85 (⟨238,294,102,14⟩ : Form) (-216) u v)
    (pr : (v:ZMod 7)^2-(7)*(u:ZMod 7)^2 ≠ 0) : False := by
  have tab : ∀ i j : ZMod 7, (j^2-(7)*i^2 ≠ 0) → (⟨238,294,102,14⟩ : Form).value i j = 0 →
      (⟨238,294,102,14⟩ : Form).co ((5319113641013158649781451513966185460942543248710872495260451:ℤ) : ZMod 7) i j ≠ 0 := by decide +kernel
  rcases tab _ _ pr w.residue with s0
  · have q := w.lift (r:= 5319113641013158649781451513966185460942543248710872495260451) (by decide +kernel) s0
    exact w.pin q
      (a:= 494189268874918300019180635651) (b:= -1513551047860698513531301555458) (c:= 4092730814024993475994040100026) (d:= 1693924816720643499111779103343)
      (by decide +kernel)

theorem p7_d7_3 (w : Cut 7 k 85 (⟨7,42,3,2⟩ : Form) (-27) u v)
    (pr : (v:ZMod 7)^2-(7)*(u:ZMod 7)^2 ≠ 0) : False := by
  have tab : ∀ i j : ZMod 7, (j^2-(7)*i^2 ≠ 0) → (⟨7,42,3,2⟩ : Form).value i j = 0 →
      (⟨7,42,3,2⟩ : Form).co ((2174291224460845416921146576410504582977777296852693646486873:ℤ) : ZMod 7) i j ≠ 0 := by decide +kernel
  rcases tab _ _ pr w.residue with s0
  · have q := w.lift (r:= 2174291224460845416921146576410504582977777296852693646486873) (by decide +kernel) s0
    exact w.pin q
      (a:= 1816051508249912985071810969680) (b:= 448555230399529850845972243787) (c:= -858656211736019998507209346883) (d:= 3659875126779534616676271083946)
      (by decide +kernel)

theorem p7_d7_4 (w : Cut 7 k 85 (⟨42,63,18,3⟩ : Form) (-27) u v)
    (pr : (v:ZMod 7)^2-(7)*(u:ZMod 7)^2 ≠ 0) : False := by
  have tab : ∀ i j : ZMod 7, (j^2-(7)*i^2 ≠ 0) → (⟨42,63,18,3⟩ : Form).value i j = 0 →
      (⟨42,63,18,3⟩ : Form).co ((3647022550072224401938116929701773915658903411742042858874551:ℤ) : ZMod 7) i j ≠ 0 := by decide +kernel
  rcases tab _ _ pr w.residue with s0
  · have q := w.lift (r:= 3647022550072224401938116929701773915658903411742042858874551) (by decide +kernel) s0
    exact w.pin q
      (a:= 258384865782592733881079291543) (b:= 1359849486902685965746105058539) (c:= -4872261499362608595871352204333) (d:= 1571818758383950379875188117598)
      (by decide +kernel)

theorem p7_d7_5 (w : Cut 7 k 85 (⟨105,126,45,6⟩ : Form) (-27) u v)
    (pr : (v:ZMod 7)^2-(7)*(u:ZMod 7)^2 ≠ 0) : False := by
  have tab : ∀ i j : ZMod 7, (j^2-(7)*i^2 ≠ 0) → (⟨105,126,45,6⟩ : Form).value i j = 0 →
      (⟨105,126,45,6⟩ : Form).co ((633104631083673514264637897619373391951257719350694964574353:ℤ) : ZMod 7) i j ≠ 0 := by decide +kernel
  rcases tab _ _ pr w.residue with s0
  · have q := w.lift (r:= 633104631083673514264637897619373391951257719350694964574353) (by decide +kernel) s0
    exact w.pin q
      (a:= 2221374576981006115728851184652) (b:= -448346565969034980484069742077) (c:= 1224332274047859720542663108381) (d:= 2918351265647246467789960577282)
      (by decide +kernel)

theorem p7_d7_6 (w : Cut 7 k 85 (⟨238,273,102,13⟩ : Form) (-27) u v)
    (pr : (v:ZMod 7)^2-(7)*(u:ZMod 7)^2 ≠ 0) : False := by
  have tab : ∀ i j : ZMod 7, (j^2-(7)*i^2 ≠ 0) → (⟨238,273,102,13⟩ : Form).value i j = 0 →
      (⟨238,273,102,13⟩ : Form).co ((1668572686877350141304993494745412094652527433145129230191087:ℤ) : ZMod 7) i j ≠ 0 := by decide +kernel
  rcases tab _ _ pr w.residue with s0
  · have q := w.lift (r:= 1668572686877350141304993494745412094652527433145129230191087) (by decide +kernel) s0
    exact w.pin q
      (a:= -30983241235943613473759648505) (b:= 1081328261457667440459640216817) (c:= -6505818390240685954703675149883) (d:= 104857021574597087522385644442)
      (by decide +kernel)

theorem p7_sum1 (w : Cut 7 k 86 (⟨1,0,0,1⟩ : Form) (2) u v)
    (pr : (u:ZMod 7) ≠ 0 ∨ (v:ZMod 7) ≠ 0) : False := by
  have tab : ∀ i j : ZMod 7, (i ≠ 0 ∨ j ≠ 0) → (⟨1,0,0,1⟩ : Form).value i j = 0 →
      (⟨1,0,0,1⟩ : Form).co ((6318360029394105225177371729221964916791430464460432090603505:ℤ) : ZMod 7) i j ≠ 0 ∨
      (⟨1,0,0,1⟩ : Form).co ((713316449489448054817179012254917598472361338762625174719697:ℤ) : ZMod 7) i j ≠ 0 ∨
      (⟨1,0,0,1⟩ : Form).co ((7031676478883553279994550741476882515263791803223057265323200:ℤ) : ZMod 7) i j ≠ 0 := by decide +kernel
  rcases tab _ _ pr w.residue with s0|s1|s2
  · have q := w.lift (r:= 6318360029394105225177371729221964916791430464460432090603505) (by decide +kernel) s0
    exact w.pin q
      (a:= 2528740340717378354429896491121) (b:= -230882549352922383568858131119) (c:= 230882549352922383568858131119) (d:= 2759622890070300737998754622240)
      (by decide +kernel)
  · have q := w.lift (r:= 713316449489448054817179012254917598472361338762625174719697) (by decide +kernel) s1
    exact w.pin q
      (a:= 230882549352922383568858131119) (b:= -2528740340717378354429896491121) (c:= 2759622890070300737998754622240) (d:= 230882549352922383568858131119)
      (by decide +kernel)
  · have q := w.lift (r:= 7031676478883553279994550741476882515263791803223057265323200) (by decide +kernel) s2
    exact w.line q
      (a:= 1) (b:= -1)
      (by decide +kernel)

theorem p7_sum2 (w : Cut 7 k 86 (⟨2,0,0,1⟩ : Form) (1) u v)
    (pr : (u:ZMod 7) ≠ 0 ∨ (v:ZMod 7) ≠ 0) : False := by
  have tab : ∀ i j : ZMod 7, (i ≠ 0 ∨ j ≠ 0) → (⟨2,0,0,1⟩ : Form).value i j = 0 →
      False := by decide +kernel
  exact tab _ _ pr w.residue

end Mordell
