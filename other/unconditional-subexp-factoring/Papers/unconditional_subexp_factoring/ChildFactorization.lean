module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.unconditional_subexp_factoring.ChildFactorizationCore

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Child Network Construction and Exact Factorization Theorem Eq. (D.16)

Continuation of `ChildFactorizationCore`: constructs the child weighted tensor networks
(`buildChildBTN`), proves size and degree contraction bounds, and establishes the exact
child factorization theorem (`exact_child_factorization_d16`).
-/

@[expose] public section

namespace Papers.unconditional_subexp_factoring.ChildFactorization

open scoped BigOperators
open Polynomial
open Papers.unconditional_subexp_factoring.MergedBailey
open Papers.unconditional_subexp_factoring.UnramifiedRing
open Papers.unconditional_subexp_factoring.CauchyKernel
open Papers.unconditional_subexp_factoring.CollisionPacking
open Papers.unconditional_subexp_factoring.ModeExpansion

/-! ### 6. Child Network Construction & Exact Factorization Theorem Eq. (D.16) -/

section ChildConstruction

variable {D : UnramData 2} {P r a P1 : ℕ}

/-- Index type for global ultrametric modes `(pkt, shift, order)`. -/
abbrev GlobalMode (numPkts i P1 : ℕ) := Fin numPkts × Fin (2 ^ (i + 1)) × Fin (P1 - 1)

/-- Ultrametric valuation weight `order + 1` of a global mode. -/
def globalModeWeight (numPkts i P1 : ℕ) (m : GlobalMode numPkts i P1) : ℕ :=
  m.2.2.val + 1

lemma globalModeWeight_pos (numPkts i P1 : ℕ) (m : GlobalMode numPkts i P1) :
    1 ≤ globalModeWeight numPkts i P1 m :=
  Nat.succ_pos _

theorem card_globalMode_weight_le (numPkts i P1 j : ℕ) :
    (Finset.univ.filter (fun m : GlobalMode numPkts i P1 =>
      globalModeWeight numPkts i P1 m = j)).card ≤ numPkts * 2 ^ (i + 1) := by
  by_cases hj : 1 ≤ j ∧ j - 1 < P1 - 1
  · let b0 : Fin (P1 - 1) := ⟨j - 1, hj.2⟩
    have hsub : Finset.univ.filter (fun m : GlobalMode numPkts i P1 =>
        globalModeWeight numPkts i P1 m = j) ⊆
        (Finset.univ : Finset (Fin numPkts × Fin (2 ^ (i + 1)))).image
          (fun p => (p.1, p.2, b0)) := by
      intro ⟨pkt, y0, b⟩ hm
      have hmw : b.val + 1 = j := (Finset.mem_filter.mp hm).2
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨(pkt, y0), ?_⟩
      exact Prod.ext rfl (Prod.ext rfl (Fin.ext (by dsimp [b0]; omega)))
    calc (Finset.univ.filter (fun m : GlobalMode numPkts i P1 =>
            globalModeWeight numPkts i P1 m = j)).card
        ≤ ((Finset.univ : Finset (Fin numPkts × Fin (2 ^ (i + 1)))).image
            (fun p => (p.1, p.2, b0))).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin numPkts × Fin (2 ^ (i + 1)))).card := Finset.card_image_le
      _ = numPkts * 2 ^ (i + 1) := by simp
  · have hemp : Finset.univ.filter (fun m : GlobalMode numPkts i P1 =>
        globalModeWeight numPkts i P1 m = j) = ∅ := by
      ext ⟨pkt, y0, b⟩
      simp only [Finset.notMem_empty, iff_false]
      intro hm
      have hmw : b.val + 1 = j := (Finset.mem_filter.mp hm).2
      have hblt := b.isLt
      omega
    rw [hemp]; simp

/-- Source child group index of a global mode. -/
def modeSource {numPkts r a : ℕ} (pktPair : Fin numPkts → Fin a → Fin r × Fin r)
    (i : Fin a) (pkt : Fin numPkts) (y0 : Fin (2 ^ (i.val + 1))) : Fin r :=
  if y0.val.testBit i.val then (pktPair pkt i).1 else (pktPair pkt i).2

/-- Target child group index of a global mode. -/
def modeTarget {numPkts r a : ℕ} (pktPair : Fin numPkts → Fin a → Fin r × Fin r)
    (i : Fin a) (pkt : Fin numPkts) (y0 : Fin (2 ^ (i.val + 1))) : Fin r :=
  if y0.val.testBit i.val then (pktPair pkt i).2 else (pktPair pkt i).1

/-- Subtype of global modes targeting child group `g`. -/
abbrev PktTargetMode {numPkts r a : ℕ} (pktPair : Fin numPkts → Fin a → Fin r × Fin r)
    (i : Fin a) (P1 : ℕ) (pkt : Fin numPkts) (g : Fin r) :=
  {p : Fin (2 ^ (i.val + 1)) × Fin (P1 - 1) // modeTarget pktPair i pkt p.1 = g}

/-- Reusable helper: if `pktPair pkt i` has distinct symbols, `pktRowSym = g`, and
`modeTarget y0 = g`, then `x` and `y0` agree at bit `i` (eliminating dependent-rewrite issues!). -/
lemma cross_testBit_of_modeTarget {numPkts r a : ℕ}
    (pktPair : Fin numPkts → Fin a → Fin r × Fin r) {i : Fin a} {pkt : Fin numPkts} {g : Fin r}
    (hne : (pktPair pkt i).1 ≠ (pktPair pkt i).2)
    {x : Fin (2 ^ a)} {y0 : Fin (2 ^ (i.val + 1))}
    (hr : pktRowSym (pktPair pkt) x i = g) (hm : modeTarget pktPair i pkt y0 = g) :
    x.val.testBit i.val = y0.val.testBit i.val := by
  have hEq : pktRowSym (pktPair pkt) x i = modeTarget pktPair i pkt y0 := hr.trans hm.symm
  unfold pktRowSym modeTarget at hEq
  cases hx : x.val.testBit i.val <;> cases hy : y0.val.testBit i.val
  · rfl
  · exfalso; simp only [hx, hy, Bool.false_eq_true, ↓reduceIte] at hEq; exact hne hEq
  · exfalso; simp only [hx, hy, Bool.false_eq_true, ↓reduceIte] at hEq; exact hne hEq.symm
  · rfl

lemma edge_pktRowSym_eq {nRow nCol M r a : ℕ} {rowOf : Fin M → Fin nRow} {colOf : Fin M → Fin nCol}
    (pk : PacketPacking rowOf colOf r a) (e : Fin M) (pkt : Fin pk.numPkts) (i : Fin a) (g : Fin r)
    (hpkt : pk.edgePkt e = pkt) (hgrp : pk.symRow (rowOf e) i = g) :
    pktRowSym (pk.pktPair pkt) (pk.edgeSlot e) i = g := by
  have h1 := pk.edge_rowSym_eq e i
  rw [hpkt] at h1
  exact h1.symm.trans hgrp

/-- Linear mode-weight coefficient for a packet slot and assignment. -/
noncomputable def modeLinForm {nRow nCol M : ℕ} {rowOf : Fin M → Fin nRow} {colOf : Fin M →
    Fin nCol}
    (D : UnramData 2) (P1 : ℕ) (pk : PacketPacking rowOf colOf r a) (i : Fin a)
    (pkt : Fin pk.numPkts) (y0 : Fin (2 ^ (i.val + 1))) (b : Fin (P1 - 1))
    (xBits : Fin M → Bool) : D.UnramQuot P1 :=
  if (pk.pktPair pkt i).1 = (pk.pktPair pkt i).2 then 0
  else
    ∑ e' ∈ Finset.univ.filter (fun e' : Fin M =>
        pk.edgePkt e' = pkt ∧ tileBase i.val (pk.edgeSlot e').val = y0.val),
      if xBits e' then ((tileIdx i.val (pk.edgeSlot e').val : ℕ) : D.UnramQuot P1) ^ b.val else 0

-- Top-level canonical child sets and equivalences (eliminating all duplicate-equiv mismatches!).
/-- Row vertices belonging to child group `g`. -/
def childOldRowG (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (i : Fin a) (g : Fin r) : Finset (Fin G.nRow) :=
  Finset.univ.filter (fun u : Fin G.nRow => pk.symRow u i = g)

/-- Column vertices belonging to child group `g`. -/
def childOldColG (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (i : Fin a) (g : Fin r) : Finset (Fin G.nCol) :=
  Finset.univ.filter (fun v : Fin G.nCol => pk.symCol v i = g)

/-- Row ports inside child group `g`. -/
def childRowPortsG (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (i : Fin a) (g : Fin r) : Finset (Fin G.M) :=
  Finset.univ.filter (fun e : Fin G.M => pk.symRow (G.rowOf e) i = g)

/-- Column ports inside child group `g`. -/
def childColPortsG (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (i : Fin a) (g : Fin r) : Finset (Fin G.M) :=
  Finset.univ.filter (fun e : Fin G.M => pk.symCol (G.colOf e) i = g)

/-- Canonical `Fin` enumeration of a subset of child vertices. -/
noncomputable def childVertEquiv (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (i : Fin a) (g : Fin r) :
    ({u : Fin G.nRow // u ∈ childOldRowG G pk i g} ⊕
      {v : Fin G.nCol // v ∈ childOldColG G pk i g}) ≃
      Fin ((childOldRowG G pk i g).card + (childOldColG G pk i g).card) :=
  (Equiv.sumCongr
    (Fintype.equivFinOfCardEq (Fintype.card_coe (childOldRowG G pk i g)))
    (Fintype.equivFinOfCardEq (Fintype.card_coe (childOldColG G pk i g)))).trans finSumFinEquiv

/-- Canonical `Fin` enumeration of child packet ports. -/
noncomputable def childPortEquiv (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (i : Fin a) (g : Fin r) :
    ({e : Fin G.M // e ∈ childRowPortsG G pk i g} ⊕ {e : Fin G.M // e ∈ childColPortsG G pk i g}) ≃
      Fin ((childRowPortsG G pk i g).card + (childColPortsG G pk i g).card) :=
  (Equiv.sumCongr
    (Fintype.equivFinOfCardEq (Fintype.card_coe (childRowPortsG G pk i g)))
    (Fintype.equivFinOfCardEq (Fintype.card_coe (childColPortsG G pk i g)))).trans finSumFinEquiv

/-- Row vertices in packet `q` routed into child group `g`. -/
def childPktRows (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (i : Fin a) (pkt : Fin pk.numPkts) (g : Fin r) : Finset (Fin G.M) :=
  Finset.univ.filter (fun e : Fin G.M => pk.edgePkt e = pkt ∧ pk.symRow (G.rowOf e) i = g)

/-- Column vertices in packet `q` routed into child group `g`. -/
def childPktCols (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (i : Fin a) (pkt : Fin pk.numPkts) (g : Fin r) : Finset (Fin G.M) :=
  Finset.univ.filter (fun e : Fin G.M => pk.edgePkt e = pkt ∧ pk.symCol (G.colOf e) i = g)

/-- Row-endpoint map of child network `g`. -/
noncomputable def childRowOf (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (i : Fin a) (g : Fin r)
    (pe : Fin ((childRowPortsG G pk i g).card + (childColPortsG G pk i g).card)) :
    Fin ((childOldRowG G pk i g).card + (childOldColG G pk i g).card) :=
  match (childPortEquiv G pk i g).symm pe with
  | Sum.inl e => childVertEquiv G pk i g (Sum.inl ⟨G.rowOf e.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp e.2).2⟩⟩)
  | Sum.inr e => childVertEquiv G pk i g (Sum.inr ⟨G.colOf e.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp e.2).2⟩⟩)

/-- Column-endpoint map of child network `g`. -/
noncomputable def childColOf (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (i : Fin a) (g : Fin r)
    (pe : Fin ((childRowPortsG G pk i g).card + (childColPortsG G pk i g).card)) :
    Fin pk.numPkts :=
  match (childPortEquiv G pk i g).symm pe with
  | Sum.inl e => pk.edgePkt e.1
  | Sum.inr e => pk.edgePkt e.1

lemma mem_childRowPortsG_of_pkt (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (i : Fin a) (pkt : Fin pk.numPkts) (g : Fin r) {e : Fin G.M}
    (he : e ∈ childPktRows G pk i pkt g) : e ∈ childRowPortsG G pk i g :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩

lemma mem_childColPortsG_of_pkt (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (i : Fin a) (pkt : Fin pk.numPkts) (g : Fin r) {e : Fin G.M}
    (he : e ∈ childPktCols G pk i pkt g) : e ∈ childColPortsG G pk i g :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩

/-- Local affine term for row port `e` in `(pkt, g)` using `xBits, yBits`. -/
noncomputable def pktLocTerm (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (P1 : ℕ) (t : ℤ) (hi : intVal 2 t < a) (ζq : D.UnramQuot P1)
    (pkt : Fin pk.numPkts) (g : Fin r)
    (getX : {e : Fin G.M // e ∈ childPktCols G pk ⟨intVal 2 t, hi⟩ pkt g} → Bool)
    (getY : {e : Fin G.M // e ∈ childPktRows G pk ⟨intVal 2 t, hi⟩ pkt g} → Bool)
    (e : {e : Fin G.M // e ∈ childPktRows G pk ⟨intVal 2 t, hi⟩ pkt g}) : D.UnramQuot P1 :=
  aff (getY e)
    (∑ e' ∈ (childPktCols G pk ⟨intVal 2 t, hi⟩ pkt g).attach,
      if getX e' then
        (WShiftedQuot D a P1 t ((pk.edgeSlot e'.1).val - (pk.edgeSlot e.1).val)).eval ζq
      else 0)

/-- Signed mode coefficient for row port `e` in `(pkt, g)` and target mode `m`. -/
noncomputable def pktModeCoeff (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    {t : ℤ} (ht : t ∈ (gridS 2 a).erase 0) (hi : intVal 2 t < a)
    (hP1 : 1 ≤ P1) (ζq : D.UnramQuot P1)
    (pkt : Fin pk.numPkts) (g : Fin r)
    (getY : {e : Fin G.M // e ∈ childPktRows G pk ⟨intVal 2 t, hi⟩ pkt g} → Bool)
    (e : {e : Fin G.M // e ∈ childPktRows G pk ⟨intVal 2 t, hi⟩ pkt g})
    (m : PktTargetMode pk.pktPair ⟨intVal 2 t, hi⟩ P1 pkt g) : D.UnramQuot P1 :=
  if hne : (pk.pktPair pkt ⟨intVal 2 t, hi⟩).1 ≠ (pk.pktPair pkt ⟨intVal 2 t, hi⟩).2 then
    have hcross : (pk.edgeSlot e.1).val.testBit (intVal 2 t) = m.1.1.val.testBit (intVal 2 t) :=
      cross_testBit_of_modeTarget pk.pktPair hne
        (edge_pktRowSym_eq pk e.1 pkt ⟨intVal 2 t, hi⟩ g
          (Finset.mem_filter.mp e.2).2.1 (Finset.mem_filter.mp e.2).2.2)
        m.2
    let c := modeCoeffQuot D hP1 (Finset.mem_erase.mp ht).1 hi hcross ζq m.1.2.val
    if getY e then c else -c
  else 0

/-- Construct the child `WeightedBTN D P1` for group `g : Fin r` and mode-exponent tuple
`beta : GlobalMode pk.numPkts i P1 -> Fin P1` (OpenAI [378] Section D.4.6). -/
noncomputable def buildChildBTN
    (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    {t : ℤ} (ht : t ∈ (gridS 2 a).erase 0) (hi : intVal 2 t < a)
    (hP1 : 1 ≤ P1) (hPP1 : P ≤ P1) (ζq : D.UnramQuot P1)
    (g : Fin r) (β : GlobalMode pk.numPkts (intVal 2 t) P1 → Fin P1) :
    WeightedBTN D P1 :=
  let i : Fin a := ⟨intVal 2 t, hi⟩
  { nRow := (childOldRowG G pk i g).card + (childOldColG G pk i g).card
    nCol := pk.numPkts
    M := (childRowPortsG G pk i g).card + (childColPortsG G pk i g).card
    rowOf := childRowOf G pk i g
    colOf := childColOf G pk i g
    scalar := 1
    rowPrec := fun u =>
      match (childVertEquiv G pk i g).symm u with
      | Sum.inl uR => G.rowPrec uR.1
      | Sum.inr uC => G.colPrec uC.1
    colPrec := fun _ => P1
    hRowPrec := fun u => by
      cases (childVertEquiv G pk i g).symm u with
      | inl uR => exact ⟨(G.hRowPrec uR.1).1, le_trans (G.hRowPrec uR.1).2 hPP1⟩
      | inr uC => exact ⟨(G.hColPrec uC.1).1, le_trans (G.hColPrec uC.1).2 hPP1⟩
    hColPrec := fun _ => ⟨hP1, le_rfl⟩
    rowVal := fun u f =>
      match h : (childVertEquiv G pk i g).symm u with
      | Sum.inl uR =>
        G.rowVal uR.1 (fun e =>
          have hmem : e.1 ∈ childRowPortsG G pk i g := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by rw [e.2]; exact (Finset.mem_filter.mp uR.2).2⟩
          f ⟨childPortEquiv G pk i g (Sum.inl ⟨e.1, hmem⟩), by
            simp only [childRowOf, Equiv.symm_apply_apply]
            have hsub : (⟨G.rowOf e.1, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩⟩ :
                {x // x ∈ childOldRowG G pk i g}) = uR := Subtype.ext e.2
            rw [hsub, ← h, Equiv.apply_symm_apply]⟩)
      | Sum.inr uC =>
        G.colVal uC.1 (fun e =>
          have hmem : e.1 ∈ childColPortsG G pk i g := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by rw [e.2]; exact (Finset.mem_filter.mp uC.2).2⟩
          f ⟨childPortEquiv G pk i g (Sum.inr ⟨e.1, hmem⟩), by
            simp only [childRowOf, Equiv.symm_apply_apply]
            have hsub : (⟨G.colOf e.1, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩⟩ :
                {x // x ∈ childOldColG G pk i g}) = uC := Subtype.ext e.2
            rw [hsub, ← h, Equiv.apply_symm_apply]⟩)
    colVal := fun pkt f =>
      let getY : {e : Fin G.M // e ∈ childPktRows G pk i pkt g} → Bool := fun e =>
        f ⟨childPortEquiv G pk i g (Sum.inl ⟨e.1, mem_childRowPortsG_of_pkt G pk i pkt g e.2⟩), by
          simp only [childColOf, Equiv.symm_apply_apply]
          exact (Finset.mem_filter.mp e.2).2.1⟩
      let getX : {e : Fin G.M // e ∈ childPktCols G pk i pkt g} → Bool := fun e =>
        f ⟨childPortEquiv G pk i g (Sum.inr ⟨e.1, mem_childColPortsG_of_pkt G pk i pkt g e.2⟩), by
          simp only [childColOf, Equiv.symm_apply_apply]
          exact (Finset.mem_filter.mp e.2).2.1⟩
      let coeffPart : D.UnramQuot P1 :=
        extractCoeff (pktLocTerm G pk P1 t hi ζq pkt g getX getY)
          (pktModeCoeff G pk ht hi hP1 ζq pkt g getY)
          (fun m => (β (pkt, m.1.1, m.1.2)).val)
      let sourcePart : D.UnramQuot P1 :=
        ∏ m ∈ Finset.univ.filter (fun p : Fin (2 ^ (i.val + 1)) × Fin (P1 - 1) =>
            modeSource pk.pktPair i pkt p.1 = g),
          (if (pk.pktPair pkt i).1 = (pk.pktPair pkt i).2 then (0 : D.UnramQuot P1)
           else
             ∑ e' ∈ (childPktCols G pk i pkt g).attach,
               if tileBase i.val (pk.edgeSlot e'.1).val = m.1.val ∧ getX e' then
                 ((tileIdx i.val (pk.edgeSlot e'.1).val : ℕ) : D.UnramQuot P1) ^ m.2.val
               else 0) ^ (β (pkt, m.1, m.2)).val
      coeffPart * sourcePart }

theorem buildChildBTN_M_le
    (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a) (hr : 0 < r)
    {t : ℤ} (ht : t ∈ (gridS 2 a).erase 0) (hi : intVal 2 t < a)
    (hP1 : 1 ≤ P1) (hPP1 : P ≤ P1) (ζq : D.UnramQuot P1)
    (g : Fin r) (β : GlobalMode pk.numPkts (intVal 2 t) P1 → Fin P1) :
    (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).M ≤ 6 * G.M / r :=
  pk.groupPorts_card_le hr ⟨intVal 2 t, hi⟩ g

theorem buildChildBTN_M_le_div_eight
    (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf 64 a)
    {t : ℤ} (ht : t ∈ (gridS 2 a).erase 0) (hi : intVal 2 t < a)
    (hP1 : 1 ≤ P1) (hPP1 : P ≤ P1) (ζq : D.UnramQuot P1)
    (g : Fin 64) (β : GlobalMode pk.numPkts (intVal 2 t) P1 → Fin P1) :
    (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).M ≤ G.M / 8 :=
  pk.groupPorts_le_div_eight ⟨intVal 2 t, hi⟩ g

theorem buildChildBTN_maxDeg_le
    (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    {t : ℤ} (ht : t ∈ (gridS 2 a).erase 0) (hi : intVal 2 t < a)
    (hP1 : 1 ≤ P1) (hPP1 : P ≤ P1) (ζq : D.UnramQuot P1)
    (g : Fin r) (β : GlobalMode pk.numPkts (intVal 2 t) P1 → Fin P1) :
    (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).maxDeg ≤ max G.maxDeg (2 * 2 ^ a) := by
  let i : Fin a := ⟨intVal 2 t, hi⟩
  unfold WeightedBTN.maxDeg
  refine max_le (Finset.sup_le fun u _ => ?_) (Finset.sup_le fun pkt _ => ?_)
  · cases hu : (childVertEquiv G pk i g).symm u with
    | inl uR =>
      have hle : (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).rowDeg u ≤ G.rowDeg uR.1 := by
        unfold WeightedBTN.rowDeg
        refine Finset.card_le_card_of_injOn
          (fun pe => match (childPortEquiv G pk i g).symm pe with
            | Sum.inl e => e.1 | Sum.inr e => e.1) ?_ ?_
        · intro pe hpe
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hpe ⊢
          have h1 : (childVertEquiv G pk i g).symm (childRowOf G pk i g pe) = Sum.inl uR := by
            rw [← hu]; exact congrArg (childVertEquiv G pk i g).symm hpe
          unfold childRowOf at h1
          cases hp : (childPortEquiv G pk i g).symm pe with
          | inl e =>
            rw [hp] at h1
            simp only [Equiv.symm_apply_apply] at h1
            exact congrArg Subtype.val (Sum.inl.inj h1)
          | inr e =>
            rw [hp] at h1
            simp only [Equiv.symm_apply_apply] at h1
            exact absurd h1 (by simp)
        · intro pe1 hpe1 pe2 hpe2 heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hpe1 hpe2
          have h1 : (childVertEquiv G pk i g).symm (childRowOf G pk i g pe1) = Sum.inl uR := by
            rw [← hu]; exact congrArg (childVertEquiv G pk i g).symm hpe1
          have h2 : (childVertEquiv G pk i g).symm (childRowOf G pk i g pe2) = Sum.inl uR := by
            rw [← hu]; exact congrArg (childVertEquiv G pk i g).symm hpe2
          unfold childRowOf at h1 h2
          cases hp1 : (childPortEquiv G pk i g).symm pe1 with
          | inl e1 =>
            cases hp2 : (childPortEquiv G pk i g).symm pe2 with
            | inl e2 =>
              simp only [hp1, hp2] at heq
              apply (childPortEquiv G pk i g).symm.injective
              rw [hp1, hp2]
              exact congrArg Sum.inl (Subtype.ext heq)
            | inr e2 =>
              rw [hp2] at h2; simp only [Equiv.symm_apply_apply] at h2; exact absurd h2 (by simp)
          | inr e1 =>
            rw [hp1] at h1; simp only [Equiv.symm_apply_apply] at h1; exact absurd h1 (by simp)
      exact le_trans hle (le_trans (G.rowDeg_le_maxDeg uR.1) (le_max_left _ _))
    | inr uC =>
      have hle : (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).rowDeg u ≤ G.colDeg uC.1 := by
        unfold WeightedBTN.rowDeg WeightedBTN.colDeg
        refine Finset.card_le_card_of_injOn
          (fun pe => match (childPortEquiv G pk i g).symm pe with
            | Sum.inl e => e.1 | Sum.inr e => e.1) ?_ ?_
        · intro pe hpe
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hpe ⊢
          have h1 : (childVertEquiv G pk i g).symm (childRowOf G pk i g pe) = Sum.inr uC := by
            rw [← hu]; exact congrArg (childVertEquiv G pk i g).symm hpe
          unfold childRowOf at h1
          cases hp : (childPortEquiv G pk i g).symm pe with
          | inl e =>
            rw [hp] at h1; simp only [Equiv.symm_apply_apply] at h1; exact absurd h1 (by simp)
          | inr e =>
            rw [hp] at h1; simp only [Equiv.symm_apply_apply] at h1
            exact congrArg Subtype.val (Sum.inr.inj h1)
        · intro pe1 hpe1 pe2 hpe2 heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hpe1 hpe2
          have h1 : (childVertEquiv G pk i g).symm (childRowOf G pk i g pe1) = Sum.inr uC := by
            rw [← hu]; exact congrArg (childVertEquiv G pk i g).symm hpe1
          have h2 : (childVertEquiv G pk i g).symm (childRowOf G pk i g pe2) = Sum.inr uC := by
            rw [← hu]; exact congrArg (childVertEquiv G pk i g).symm hpe2
          unfold childRowOf at h1 h2
          cases hp1 : (childPortEquiv G pk i g).symm pe1 with
          | inl e1 =>
            rw [hp1] at h1; simp only [Equiv.symm_apply_apply] at h1; exact absurd h1 (by simp)
          | inr e1 =>
            cases hp2 : (childPortEquiv G pk i g).symm pe2 with
            | inl e2 =>
              rw [hp2] at h2; simp only [Equiv.symm_apply_apply] at h2; exact absurd h2 (by simp)
            | inr e2 =>
              simp only [hp1, hp2] at heq
              apply (childPortEquiv G pk i g).symm.injective
              rw [hp1, hp2]
              exact congrArg Sum.inr (Subtype.ext heq)
      exact le_trans hle (le_trans (G.colDeg_le_maxDeg uC.1) (le_max_left _ _))
  · have hle : (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).colDeg pkt ≤ 2 * 2 ^ a := by
      unfold WeightedBTN.colDeg
      calc (Finset.univ.filter (fun pe => (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).colOf pe =
        pkt)).card
          ≤ (Finset.univ : Finset (Bool × Fin (2 ^ a))).card := by
            refine Finset.card_le_card_of_injOn
              (fun pe => match (childPortEquiv G pk i g).symm pe with
                | Sum.inl e => (false, pk.edgeSlot e.1)
                | Sum.inr e => (true, pk.edgeSlot e.1))
              (fun _ _ => Finset.mem_univ _) ?_
            intro pe1 hpe1 pe2 hpe2 heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hpe1 hpe2
            apply (childPortEquiv G pk i g).symm.injective
            change childColOf G pk i g pe1 = pkt at hpe1
            change childColOf G pk i g pe2 = pkt at hpe2
            unfold childColOf at hpe1 hpe2
            cases hp1 : (childPortEquiv G pk i g).symm pe1 with
            | inl e1 =>
              cases hp2 : (childPortEquiv G pk i g).symm pe2 with
              | inl e2 =>
                simp only [hp1, hp2, Prod.mk.injEq, true_and] at heq hpe1 hpe2
                exact congrArg Sum.inl
                  (Subtype.ext (pk.edge_inj (Prod.ext (hpe1.trans hpe2.symm) heq)))
              | inr e2 => simp [hp1, hp2] at heq
            | inr e1 =>
              cases hp2 : (childPortEquiv G pk i g).symm pe2 with
              | inl e2 => simp [hp1, hp2] at heq
              | inr e2 =>
                simp only [hp1, hp2, Prod.mk.injEq, true_and] at heq hpe1 hpe2
                exact congrArg Sum.inr
                  (Subtype.ext (pk.edge_inj (Prod.ext (hpe1.trans hpe2.symm) heq)))
        _ = 2 * 2 ^ a := by simp
    exact le_trans hle (le_max_right _ _)

/-! #### Factored Proof of Eq. (D.16) in 3 Clean Modular Lemmas -/

/-- Helper Lemma A: Row-level Eq. (D.12) expansion into local part + sum over targeted modes. -/
private lemma row_mode_expand_quot
    (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    {t : ℤ} (ht : t ∈ (gridS 2 a).erase 0) (hi : intVal 2 t < a)
    (hP1 : 1 ≤ P1) (ζq : D.UnramQuot P1)
    (xBits yBits : Fin G.M → Bool) (pkt : Fin pk.numPkts) (g : Fin r)
    (e : {e : Fin G.M // e ∈ childPktRows G pk ⟨intVal 2 t, hi⟩ pkt g}) :
    aff (yBits e.1) (WRowShiftedQuot G pk P1 t ζq e.1 xBits) =
      pktLocTerm G pk P1 t hi ζq pkt g (fun e' => xBits e'.1) (fun e' => yBits e'.1) e +
        ∑ m : PktTargetMode pk.pktPair ⟨intVal 2 t, hi⟩ P1 pkt g,
          pktModeCoeff G pk ht hi hP1 ζq pkt g (fun e' => yBits e'.1) e m *
            modeLinForm D P1 pk ⟨intVal 2 t, hi⟩ pkt m.1.1 m.1.2 xBits := by
  let i : Fin a := ⟨intVal 2 t, hi⟩
  have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
  have he_pkt : pk.edgePkt e.1 = pkt := (Finset.mem_filter.mp e.2).2.1
  have he_grp : pk.symRow (G.rowOf e.1) i = g := (Finset.mem_filter.mp e.2).2.2
  have he_sym : pktRowSym (pk.pktPair pkt) (pk.edgeSlot e.1) i = g :=
    edge_pktRowSym_eq pk e.1 pkt i g he_pkt he_grp
  -- Split `WRowShiftedQuot` into local (`symCol = g`) and crossing (`symCol != g`).
  have hW_split :
      WRowShiftedQuot G pk P1 t ζq e.1 xBits =
        (∑ e' ∈ (childPktCols G pk i pkt g).attach,
          if xBits e'.1 then (WShiftedQuot D a P1 t ((pk.edgeSlot e'.1).val -
            (pk.edgeSlot e.1).val)).eval ζq else 0) +
        (∑ e' ∈ Finset.univ.filter (fun e' : Fin G.M => pk.edgePkt e' = pkt ∧
          pk.symCol (G.colOf e') i ≠ g),
          if xBits e' then (WShiftedQuot D a P1 t ((pk.edgeSlot e').val -
            (pk.edgeSlot e.1).val)).eval ζq else 0) := by
    unfold WRowShiftedQuot
    simp_rw [he_pkt]
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun e' : Fin G.M => pk.edgePkt e' = pkt))
      (fun e' : Fin G.M => pk.symCol (G.colOf e') i = g)]
    congr 1
    · rw [Finset.sum_attach (childPktCols G pk i pkt g)
        (fun e' => if xBits e' then (WShiftedQuot D a P1 t ((pk.edgeSlot e').val -
          (pk.edgeSlot e.1).val)).eval ζq else 0)]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext e'; simp [childPktCols]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext e'; simp
  -- Unsigned crossing expansion.
  have hcross_eq :
      (∑ e' ∈ Finset.univ.filter (fun e' : Fin G.M => pk.edgePkt e' = pkt ∧
        pk.symCol (G.colOf e') i ≠ g),
          if xBits e' then (WShiftedQuot D a P1 t ((pk.edgeSlot e').val -
            (pk.edgeSlot e.1).val)).eval ζq else 0) =
        ∑ m : PktTargetMode pk.pktPair i P1 pkt g,
          (if hne : (pk.pktPair pkt i).1 ≠ (pk.pktPair pkt i).2 then
            modeCoeffQuot D hP1 ht0 hi
              (cross_testBit_of_modeTarget pk.pktPair hne he_sym m.2) ζq m.1.2.val
           else 0) * modeLinForm D P1 pk i pkt m.1.1 m.1.2 xBits := by
    by_cases hne : (pk.pktPair pkt i).1 = (pk.pktPair pkt i).2
    · have hemp : Finset.univ.filter (fun e' : Fin G.M => pk.edgePkt e' = pkt ∧
      pk.symCol (G.colOf e') i ≠ g) = ∅ := by
        ext e'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and, not_not]
        intro he'
        have hcol : pk.symCol (G.colOf e') i = pktColSym (pk.pktPair pkt) (pk.edgeSlot e') i := by
          have := pk.edge_colSym_eq e' i; rwa [he'] at this
        rw [hcol, ← he_sym]
        unfold pktRowSym pktColSym
        cases (pk.edgeSlot e.1).val.testBit i.val <;>
          cases (pk.edgeSlot e').val.testBit i.val <;> simp [hne]
      rw [hemp, Finset.sum_empty]
      symm
      exact Finset.sum_eq_zero (fun m _ => by simp [hne])
    · have hcross_e' : ∀ e' : Fin G.M,
          (pk.edgePkt e' = pkt ∧ pk.symCol (G.colOf e') i ≠ g) ↔
            (pk.edgePkt e' = pkt ∧ modeTarget pk.pktPair i pkt
              ⟨tileBase i.val (pk.edgeSlot e').val, tileBase_lt _ _⟩ = g) := by
        intro e'
        constructor
        · rintro ⟨hp, hcg⟩
          refine ⟨hp, ?_⟩
          have hcol : pk.symCol (G.colOf e') i = pktColSym (pk.pktPair pkt) (pk.edgeSlot e') i := by
            have := pk.edge_colSym_eq e' i; rwa [hp] at this
          have hne_sym : pktRowSym (pk.pktPair pkt) (pk.edgeSlot e.1) i ≠
              pktColSym (pk.pktPair pkt) (pk.edgeSlot e') i := by
            rw [he_sym, ← hcol]; exact Ne.symm hcg
          have hbits :=
            ((pkt_crossing_iff (pk.pktPair pkt) (pk.edgeSlot e.1) (pk.edgeSlot e') i).mp hne_sym).2
          rw [← he_sym]
          unfold modeTarget pktRowSym
          simp only [testBit_tileBase, hbits]
        · rintro ⟨hp, hmt⟩
          refine ⟨hp, ?_⟩
          have hbits : (pk.edgeSlot e.1).val.testBit i.val =
            (pk.edgeSlot e').val.testBit i.val := by
            have h1 := cross_testBit_of_modeTarget pk.pktPair hne he_sym hmt
            simpa only [testBit_tileBase] using h1
          have hne_sym :=
            (pkt_crossing_iff (pk.pktPair pkt) (pk.edgeSlot e.1) (pk.edgeSlot e') i).mpr ⟨hne,
              hbits⟩
          have hcol : pk.symCol (G.colOf e') i = pktColSym (pk.pktPair pkt) (pk.edgeSlot e') i := by
            have := pk.edge_colSym_eq e' i; rwa [hp] at this
          rw [hcol, ← he_sym]
          exact Ne.symm hne_sym
      let crossSet :=
        Finset.univ.filter (fun e' : Fin G.M => pk.edgePkt e' = pkt ∧ pk.symCol (G.colOf e') i ≠ g)
      let targetTiles :=
        Finset.univ.filter (fun y0 : Fin (2 ^ (i.val + 1)) => modeTarget pk.pktPair i pkt y0 = g)
      have hfib := Finset.sum_fiberwise_of_maps_to
        (g := fun e' : Fin G.M => (⟨tileBase i.val (pk.edgeSlot e').val,
          tileBase_lt _ _⟩ : Fin (2 ^ (i.val + 1))))
        (s := crossSet) (t := targetTiles)
        (fun e' he' => by
          simp only [crossSet, targetTiles, Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
          exact ((hcross_e' e').mp he').2)
        (fun e' => if xBits e' then (WShiftedQuot D a P1 t ((pk.edgeSlot e').val -
          (pk.edgeSlot e.1).val)).eval ζq else 0)
      change ∑ e' ∈ crossSet, _ = _
      rw [← hfib, ← Finset.sum_attach targetTiles]
      let eTM : PktTargetMode pk.pktPair i P1 pkt g ≃
          {y0 : Fin (2 ^ (i.val + 1)) // y0 ∈ targetTiles} × Fin (P1 - 1) :=
        { toFun := fun m => (⟨m.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩⟩, m.1.2)
          invFun := fun p => ⟨(p.1.1, p.2), (Finset.mem_filter.mp p.1.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp eTM.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun y0 _ => ?_)
      have hy0_mt : modeTarget pk.pktPair i pkt y0.1 = g := (Finset.mem_filter.mp y0.2).2
      have hcross_y0 : (pk.edgeSlot e.1).val.testBit (intVal 2 t) = y0.1.val.testBit (intVal 2 t) :=
        cross_testBit_of_modeTarget pk.pktPair hne he_sym hy0_mt
      have hset_eq :
          crossSet.filter (fun e' : Fin G.M =>
              (⟨tileBase i.val (pk.edgeSlot e').val, tileBase_lt _ _⟩ : Fin (2 ^ (i.val + 1))) =
                y0.1) =
            Finset.univ.filter (fun e' : Fin G.M =>
              pk.edgePkt e' = pkt ∧ tileBase i.val (pk.edgeSlot e').val = y0.1.val) := by
        ext e'
        simp only [crossSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hp, _⟩, htb⟩; exact ⟨hp, congrArg Fin.val htb⟩
        · rintro ⟨hp, htb⟩
          have hmt' : modeTarget pk.pktPair i pkt ⟨tileBase i.val (pk.edgeSlot e').val,
            tileBase_lt _ _⟩ = g := by
            have : (⟨tileBase i.val (pk.edgeSlot e').val, tileBase_lt _ _⟩ :
                Fin (2 ^ (i.val + 1))) =
              y0.1 :=
              Fin.ext htb
            rw [this]; exact hy0_mt
          exact ⟨(hcross_e' e').mpr ⟨hp, hmt'⟩, Fin.ext htb⟩
      rw [hset_eq]
      have hexp_e' : ∀ e' ∈ Finset.univ.filter (fun e' : Fin G.M =>
            pk.edgePkt e' = pkt ∧ tileBase i.val (pk.edgeSlot e').val = y0.1.val),
          (if xBits e' then (WShiftedQuot D a P1 t ((pk.edgeSlot e').val -
            (pk.edgeSlot e.1).val)).eval ζq else 0) =
            ∑ b : Fin (P1 - 1),
              modeCoeffQuot D hP1 ht0 hi hcross_y0 ζq b.val *
                (if xBits e' then
                  ((tileIdx i.val (pk.edgeSlot e').val : ℕ) : D.UnramQuot P1) ^ b.val
                else 0) := by
        intro e' he'
        have htb : tileBase (intVal 2 t) (pk.edgeSlot e').val = y0.1.val :=
          (Finset.mem_filter.mp he').2.2
        have hcross_e : (pk.edgeSlot e.1).val.testBit (intVal 2 t) =
          (pk.edgeSlot e').val.testBit (intVal 2 t) := by
          rw [hcross_y0, ← htb, testBit_tileBase]
        by_cases hXe' : xBits e'
        · simp only [hXe', ↓reduceIte]
          rw [modeExpansion_quot_eq D hP1 ht hi
            (pk.edgeSlot e.1).isLt (pk.edgeSlot e').isLt hcross_e ζq]
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          have hcoeff_eq : ∀ {y1 y2 : ℕ} (hy12 : y1 = y2)
              (hc1 : (pk.edgeSlot e.1).val.testBit (intVal 2 t) = y1.testBit (intVal 2 t))
              (hc2 : (pk.edgeSlot e.1).val.testBit (intVal 2 t) = y2.testBit (intVal 2 t)),
              modeCoeffQuot D hP1 ht0 hi hc1 ζq b.val =
                modeCoeffQuot D hP1 ht0 hi hc2 ζq b.val := by
            intro y1 y2 hy12 hc1 hc2; subst hy12; rfl
          rw [hcoeff_eq htb _ hcross_y0]
        · simp [hXe']
      rw [Finset.sum_congr rfl hexp_e', Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [← Finset.mul_sum]
      simp only [eTM, Equiv.coe_fn_symm_mk, dite_eq_left hne, modeLinForm, ite_eq_right hne]
  rw [hW_split, hcross_eq]
  cases hYe : yBits e.1
  · simp only [aff, pktLocTerm, pktModeCoeff, hYe, Bool.false_eq_true, ↓reduceIte,
    sub_add_eq_sub_sub]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun m _ => ?_)
    split_ifs <;> ring
  · simp only [aff, pktLocTerm, pktModeCoeff, hYe, ↓reduceIte]
    rfl

/-- Helper Lemma A2: `2^(sum (b+1)*beta)` divides each packet `extractCoeff`. -/
private lemma pkt_extractCoeff_dvd
    (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    {t : ℤ} (ht : t ∈ (gridS 2 a).erase 0) (hi : intVal 2 t < a)
    (hP1 : 1 ≤ P1) (ζq : D.UnramQuot P1) (xBits yBits : Fin G.M → Bool)
    (pkt : Fin pk.numPkts) (g : Fin r) (β : GlobalMode pk.numPkts (intVal 2 t) P1 → Fin P1) :
    (2 : D.UnramQuot P1) ^
        (∑ m : PktTargetMode pk.pktPair ⟨intVal 2 t, hi⟩ P1 pkt g,
          (m.1.2.val + 1) * (β (pkt, m.1.1, m.1.2)).val) ∣
      extractCoeff (pktLocTerm G pk P1 t hi ζq pkt g (fun e' => xBits e'.1) (fun e' => yBits e'.1))
        (pktModeCoeff G pk ht hi hP1 ζq pkt g (fun e' => yBits e'.1))
        (fun m => (β (pkt, m.1.1, m.1.2)).val) := by
  have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
  exact extractCoeff_dvd_of_mode_dvd
    (pktLocTerm G pk P1 t hi ζq pkt g (fun e' => xBits e'.1) (fun e' => yBits e'.1))
    (pktModeCoeff G pk ht hi hP1 ζq pkt g (fun e' => yBits e'.1))
    (fun m => m.1.2.val + 1)
    (fun e m => by
      simp only [pktModeCoeff]
      split_ifs with hne hY
      · exact modeCoeffQuot_dvd D hP1 ht0 hi _ ζq m.1.2.val
      · exact dvd_neg.mpr (modeCoeffQuot_dvd D hP1 ht0 hi _ ζq m.1.2.val)
      · exact dvd_zero _)
    (fun m => (β (pkt, m.1.1, m.1.2)).val)

/-- Helper Lemma B: Full product over `e : Fin G.M` expanded into `validModeTuples`. -/
private lemma prod_row_expand_validModeTuples
    (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    {t : ℤ} (ht : t ∈ (gridS 2 a).erase 0) (hi : intVal 2 t < a)
    (hP1 : 1 ≤ P1) (ζq : D.UnramQuot P1) (xBits yBits : Fin G.M → Bool) :
    ∏ e : Fin G.M, aff (yBits e) (WRowShiftedQuot G pk P1 t ζq e xBits) =
      ∑ β ∈ validModeTuples (globalModeWeight pk.numPkts (intVal 2 t) P1) P1,
        (∏ pg : Fin pk.numPkts × Fin r,
            extractCoeff
              (pktLocTerm G pk P1 t hi ζq pg.1 pg.2
                (fun e' => xBits e'.1) (fun e' => yBits e'.1))
              (pktModeCoeff G pk ht hi hP1 ζq pg.1 pg.2 (fun e' => yBits e'.1))
              (fun m => (β (pg.1, m.1.1, m.1.2)).val)) *
        (∏ m : GlobalMode pk.numPkts (intVal 2 t) P1,
            (modeLinForm D P1 pk ⟨intVal 2 t, hi⟩ m.1 m.2.1 m.2.2 xBits) ^ (β m).val) := by
  let i : Fin a := ⟨intVal 2 t, hi⟩
  have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
  have h2P1_zero : (2 : D.UnramQuot P1) ^ P1 = 0 := by
    have h0 : ((2 ^ P1 : ℕ) : ZMod (2 ^ P1)) = 0 := ZMod.natCast_self (2 ^ P1)
    have h1 : (2 : D.UnramQuot P1) ^ P1 =
      AdjoinRoot.of (D.fModPow P1) ((2 ^ P1 : ℕ) : ZMod (2 ^ P1)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, map_pow, map_ofNat]
    rw [h1, h0, map_zero]
  have hfib_e := Finset.prod_fiberwise_of_maps_to
    (g := fun e : Fin G.M => (pk.edgePkt e, pk.symRow (G.rowOf e) i))
    (s := (Finset.univ : Finset (Fin G.M)))
    (t := (Finset.univ : Finset (Fin pk.numPkts × Fin r)))
    (fun _ _ => Finset.mem_univ _)
    (fun e => aff (yBits e) (WRowShiftedQuot G pk P1 t ζq e xBits))
  rw [← hfib_e]
  have hpg_each : ∀ pg : Fin pk.numPkts × Fin r,
      (∏ e ∈ Finset.univ.filter (fun e : Fin G.M => (pk.edgePkt e, pk.symRow (G.rowOf e) i) = pg),
          aff (yBits e) (WRowShiftedQuot G pk P1 t ζq e xBits)) =
        ∑ β_pg : PktTargetMode pk.pktPair i P1 pg.1 pg.2 → Fin P1,
          extractCoeff
            (pktLocTerm G pk P1 t hi ζq pg.1 pg.2
              (fun e' => xBits e'.1) (fun e' => yBits e'.1))
            (pktModeCoeff G pk ht hi hP1 ζq pg.1 pg.2 (fun e' => yBits e'.1))
            (fun m => (β_pg m).val) *
            ∏ m : PktTargetMode pk.pktPair i P1 pg.1 pg.2,
              (modeLinForm D P1 pk i pg.1 m.1.1 m.1.2 xBits) ^ (β_pg m).val := by
    intro ⟨pkt, g⟩
    have hfilt : Finset.univ.filter (fun e : Fin G.M => (pk.edgePkt e, pk.symRow (G.rowOf e) i) =
      (pkt, g)) =
        childPktRows G pk i pkt g := by
      ext e; simp [childPktRows, Prod.ext_iff]
    rw [hfilt, ← Finset.prod_attach (childPktRows G pk i pkt g)]
    change ∏ e : {e : Fin G.M // e ∈ childPktRows G pk i pkt g},
        aff (yBits e.1) (WRowShiftedQuot G pk P1 t ζq e.1 xBits) = _
    simp_rw [row_mode_expand_quot G pk ht hi hP1 ζq xBits yBits pkt g]
    refine prod_add_sum_eq_sum_extractCoeff_quot hP1 _ _ _
      (fun m => m.1.2.val + 1) (fun _ => Nat.succ_pos _) (fun e m => ?_)
    simp only [pktModeCoeff]
    split_ifs with hne hY
    · exact modeCoeffQuot_dvd D hP1 ht0 hi _ ζq m.1.2.val
    · exact dvd_neg.mpr (modeCoeffQuot_dvd D hP1 ht0 hi _ ζq m.1.2.val)
    · exact dvd_zero _
  simp_rw [hpg_each]
  let eqMode :
      (∀ pg : Fin pk.numPkts × Fin r, PktTargetMode pk.pktPair i P1 pg.1 pg.2 → Fin P1) ≃
        (GlobalMode pk.numPkts (intVal 2 t) P1 → Fin P1) :=
    { toFun := fun βs m => βs (m.1, modeTarget pk.pktPair i m.1 m.2.1) ⟨(m.2.1, m.2.2), rfl⟩
      invFun := fun β pg m => β (pg.1, m.1.1, m.1.2)
      left_inv := fun βs => by
        funext ⟨pkt, g⟩ ⟨⟨y0, b⟩, hm⟩
        dsimp only at hm ⊢
        subst hm; rfl
      right_inv := fun β => by funext ⟨pkt, y0, b⟩; rfl }
  -- Helper bijection between `PktTargetMode` and the `(pkt, g)` fiber of `GlobalMode`.
  let fiberEquiv (pkt : Fin pk.numPkts) (g : Fin r) :
      PktTargetMode pk.pktPair i P1 pkt g ≃
        {m : GlobalMode pk.numPkts (intVal 2 t) P1 //
          m ∈ Finset.univ.filter (fun m => (m.1, modeTarget pk.pktPair i m.1 m.2.1) = (pkt, g))} :=
    { toFun := fun m => ⟨(pkt, m.1.1, m.1.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Prod.ext rfl m.2⟩⟩
      invFun := fun m => ⟨(m.1.2.1, m.1.2.2), by
        have h := (Finset.mem_filter.mp m.2).2
        have hp : m.1.1 = pkt := congrArg Prod.fst h
        have hg : modeTarget pk.pktPair i m.1.1 m.1.2.1 = g := congrArg Prod.snd h
        simpa [hp] using hg⟩
      left_inv := fun _ => rfl
      right_inv := fun m => by
        apply Subtype.ext
        have hp : m.1.1 = pkt := congrArg Prod.fst (Finset.mem_filter.mp m.2).2
        exact Prod.ext hp.symm rfl }
  rw [Fintype.prod_sum, ← Equiv.sum_comp eqMode.symm]
  have hterm_eq : ∀ β : GlobalMode pk.numPkts (intVal 2 t) P1 → Fin P1,
      (∏ pg : Fin pk.numPkts × Fin r,
          extractCoeff
            (pktLocTerm G pk P1 t hi ζq pg.1 pg.2
              (fun e' => xBits e'.1) (fun e' => yBits e'.1))
            (pktModeCoeff G pk ht hi hP1 ζq pg.1 pg.2 (fun e' => yBits e'.1))
            (fun m => (eqMode.symm β pg m).val) *
          ∏ m : PktTargetMode pk.pktPair i P1 pg.1 pg.2,
            (modeLinForm D P1 pk i pg.1 m.1.1 m.1.2 xBits) ^ (eqMode.symm β pg m).val) =
        (∏ pg : Fin pk.numPkts × Fin r,
            extractCoeff
              (pktLocTerm G pk P1 t hi ζq pg.1 pg.2
                (fun e' => xBits e'.1) (fun e' => yBits e'.1))
              (pktModeCoeff G pk ht hi hP1 ζq pg.1 pg.2 (fun e' => yBits e'.1))
              (fun m => (β (pg.1, m.1.1, m.1.2)).val)) *
        (∏ m : GlobalMode pk.numPkts (intVal 2 t) P1,
            (modeLinForm D P1 pk i m.1 m.2.1 m.2.2 xBits) ^ (β m).val) := by
    intro β
    rw [Finset.prod_mul_distrib]
    congr 1
    have hfib_m := Finset.prod_fiberwise_of_maps_to
      (g := fun m : GlobalMode pk.numPkts (intVal 2 t) P1 => (m.1,
        modeTarget pk.pktPair i m.1 m.2.1))
      (s := (Finset.univ : Finset (GlobalMode pk.numPkts (intVal 2 t) P1)))
      (t := (Finset.univ : Finset (Fin pk.numPkts × Fin r)))
      (fun _ _ => Finset.mem_univ _)
      (fun m => (modeLinForm D P1 pk i m.1 m.2.1 m.2.2 xBits) ^ (β m).val)
    rw [← hfib_m]
    refine Finset.prod_congr rfl (fun ⟨pkt, g⟩ _ => ?_)
    rw [← Finset.prod_attach (Finset.univ.filter _)]
    exact Equiv.prod_comp (fiberEquiv pkt g)
      (fun m => (modeLinForm D P1 pk i m.1.1 m.1.2.1 m.1.2.2 xBits) ^ (β m.1).val)
  simp_rw [hterm_eq]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) (fun β _ hnot => ?_)
  simp only [validModeTuples, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
  have hsum_part :
      (∑ m : GlobalMode pk.numPkts (intVal 2 t) P1,
          globalModeWeight pk.numPkts (intVal 2 t) P1 m * (β m).val) =
        ∑ pg : Fin pk.numPkts × Fin r,
          ∑ m : PktTargetMode pk.pktPair i P1 pg.1 pg.2,
            (m.1.2.val + 1) * (β (pg.1, m.1.1, m.1.2)).val := by
    have hfib_w := Finset.sum_fiberwise_of_maps_to
      (g := fun m : GlobalMode pk.numPkts (intVal 2 t) P1 => (m.1,
        modeTarget pk.pktPair i m.1 m.2.1))
      (s := (Finset.univ : Finset (GlobalMode pk.numPkts (intVal 2 t) P1)))
      (t := (Finset.univ : Finset (Fin pk.numPkts × Fin r)))
      (fun _ _ => Finset.mem_univ _)
      (fun m => globalModeWeight pk.numPkts (intVal 2 t) P1 m * (β m).val)
    rw [← hfib_w]
    refine Finset.sum_congr rfl (fun ⟨pkt, g⟩ _ => ?_)
    rw [← Finset.sum_attach (Finset.univ.filter _)]
    exact (Equiv.sum_comp (fiberEquiv pkt g)
      (fun m => globalModeWeight pk.numPkts (intVal 2 t) P1 m.1 * (β m.1).val)).symm
  have hdvd_prod :
      (2 : D.UnramQuot P1) ^ (∑ m : GlobalMode pk.numPkts (intVal 2 t) P1,
          globalModeWeight pk.numPkts (intVal 2 t) P1 m * (β m).val) ∣
        ∏ pg : Fin pk.numPkts × Fin r,
          extractCoeff
            (pktLocTerm G pk P1 t hi ζq pg.1 pg.2
              (fun e' => xBits e'.1) (fun e' => yBits e'.1))
            (pktModeCoeff G pk ht hi hP1 ζq pg.1 pg.2 (fun e' => yBits e'.1))
            (fun m => (β (pg.1, m.1.1, m.1.2)).val) := by
    rw [hsum_part, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun ⟨pkt, g⟩ _ =>
      pkt_extractCoeff_dvd G pk ht hi hP1 ζq xBits yBits pkt g β)
  have hzero : ∏ pg : Fin pk.numPkts × Fin r,
      extractCoeff
        (pktLocTerm G pk P1 t hi ζq pg.1 pg.2 (fun e' => xBits e'.1) (fun e' => yBits e'.1))
        (pktModeCoeff G pk ht hi hP1 ζq pg.1 pg.2 (fun e' => yBits e'.1))
        (fun m => (β (pg.1, m.1.1, m.1.2)).val) = 0 := by
    have h1 := dvd_trans (pow_dvd_pow (2 : D.UnramQuot P1) hnot) hdvd_prod
    rwa [h2P1_zero, zero_dvd_iff] at h1
  rw [hzero, zero_mul]

/-- **OpenAI [378] Exact Child Factorization Theorem Eq. (D.16):**
At every active node `t in gridS 2 a \ {0}` with `intVal 2 t < a` and every interpolation
point `ζq : D.UnramQuot P1` (`1 <= P <= P1`), the deformed partition function factors EXACTLY
modulo `2^P1` as the sum over valid mode-exponent tuples `beta` of the product of the `r`
child network contractions! -/
theorem exact_child_factorization_d16
    (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    {t : ℤ} (ht : t ∈ (gridS 2 a).erase 0) (hi : intVal 2 t < a)
    (hP1 : 1 ≤ P1) (hPP1 : P ≤ P1) (ζq : D.UnramQuot P1) :
    FShiftedEvalQuot G pk P1 t ζq =
      ∑ β ∈ validModeTuples (globalModeWeight pk.numPkts (intVal 2 t) P1) P1,
        ∏ g : Fin r, (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).weightedZ := by
  let i : Fin a := ⟨intVal 2 t, hi⟩
  unfold FShiftedEvalQuot
  simp_rw [prod_row_expand_validModeTuples G pk ht hi hP1 ζq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      (∑ yBits : Fin G.M → Bool, ∑ xBits : Fin G.M → Bool,
          ∑ β ∈ validModeTuples (globalModeWeight pk.numPkts (intVal 2 t) P1) P1,
            (∏ u : Fin G.nRow, D.canonLift (P1 := P1) (G.rowVal u (fun e => yBits e.1))) *
              (∏ v : Fin G.nCol, D.canonLift (P1 := P1) (G.colVal v (fun e => xBits e.1))) *
              ((∏ pg : Fin pk.numPkts × Fin r,
                  extractCoeff
                    (pktLocTerm G pk P1 t hi ζq pg.1 pg.2
                      (fun e' => xBits e'.1) (fun e' => yBits e'.1))
                    (pktModeCoeff G pk ht hi hP1 ζq pg.1 pg.2 (fun e' => yBits e'.1))
                    (fun m => (β (pg.1, m.1.1, m.1.2)).val)) *
               (∏ m : GlobalMode pk.numPkts (intVal 2 t) P1,
                  (modeLinForm D P1 pk i m.1 m.2.1 m.2.2 xBits) ^ (β m).val))) =
        ∑ β ∈ validModeTuples (globalModeWeight pk.numPkts (intVal 2 t) P1) P1,
          ∑ xy : (Fin G.M → Bool) × (Fin G.M → Bool),
            (∏ u : Fin G.nRow, D.canonLift (P1 := P1) (G.rowVal u (fun e => xy.2 e.1))) *
              (∏ v : Fin G.nCol, D.canonLift (P1 := P1) (G.colVal v (fun e => xy.1 e.1))) *
              ((∏ pg : Fin pk.numPkts × Fin r,
                  extractCoeff
                    (pktLocTerm G pk P1 t hi ζq pg.1 pg.2
                      (fun e' => xy.1 e'.1) (fun e' => xy.2 e'.1))
                    (pktModeCoeff G pk ht hi hP1 ζq pg.1 pg.2 (fun e' => xy.2 e'.1))
                    (fun m => (β (pg.1, m.1.1, m.1.2)).val)) *
               (∏ m : GlobalMode pk.numPkts (intVal 2 t) P1,
                  (modeLinForm D P1 pk i m.1 m.2.1 m.2.2 xy.1) ^ (β m).val)) := by
    have hinner : ∀ yBits : Fin G.M → Bool,
        (∑ xBits : Fin G.M → Bool,
            ∑ β ∈ validModeTuples (globalModeWeight pk.numPkts (intVal 2 t) P1) P1,
              (∏ u : Fin G.nRow, D.canonLift (P1 := P1) (G.rowVal u (fun e => yBits e.1))) *
                (∏ v : Fin G.nCol, D.canonLift (P1 := P1) (G.colVal v (fun e => xBits e.1))) *
                ((∏ pg : Fin pk.numPkts × Fin r,
                    extractCoeff
                      (pktLocTerm G pk P1 t hi ζq pg.1 pg.2
                        (fun e' => xBits e'.1) (fun e' => yBits e'.1))
                      (pktModeCoeff G pk ht hi hP1 ζq pg.1 pg.2 (fun e' => yBits e'.1))
                      (fun m => (β (pg.1, m.1.1, m.1.2)).val)) *
                 (∏ m : GlobalMode pk.numPkts (intVal 2 t) P1,
                    (modeLinForm D P1 pk i m.1 m.2.1 m.2.2 xBits) ^ (β m).val))) =
          ∑ β ∈ validModeTuples (globalModeWeight pk.numPkts (intVal 2 t) P1) P1,
            ∑ xBits : Fin G.M → Bool,
              (∏ u : Fin G.nRow, D.canonLift (P1 := P1) (G.rowVal u (fun e => yBits e.1))) *
                (∏ v : Fin G.nCol, D.canonLift (P1 := P1) (G.colVal v (fun e => xBits e.1))) *
                ((∏ pg : Fin pk.numPkts × Fin r,
                    extractCoeff
                      (pktLocTerm G pk P1 t hi ζq pg.1 pg.2
                        (fun e' => xBits e'.1) (fun e' => yBits e'.1))
                      (pktModeCoeff G pk ht hi hP1 ζq pg.1 pg.2 (fun e' => yBits e'.1))
                      (fun m => (β (pg.1, m.1.1, m.1.2)).val)) *
                 (∏ m : GlobalMode pk.numPkts (intVal 2 t) P1,
                    (modeLinForm D P1 pk i m.1 m.2.1 m.2.2 xBits) ^ (β m).val)) :=
      fun _ => Finset.sum_comm
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  -- Exact bit-partition equivalence between `(X, Y)` and `∀ g : Fin r, (Fin (child g).M → Bool)`.
  let fBits (xy : (Fin G.M → Bool) × (Fin G.M → Bool)) (g : Fin r)
      (pe : Fin ((childRowPortsG G pk i g).card + (childColPortsG G pk i g).card)) : Bool :=
    match (childPortEquiv G pk i g).symm pe with
    | Sum.inl e => xy.2 e.1
    | Sum.inr e => xy.1 e.1
  let eqBits : ((Fin G.M → Bool) × (Fin G.M → Bool)) ≃
      (∀ g : Fin r, Fin (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).M → Bool) :=
    { toFun := fBits
      invFun := fun bits =>
        (fun e => bits (pk.symCol (G.colOf e) i)
            (childPortEquiv G pk i _ (Sum.inr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)),
         fun e => bits (pk.symRow (G.rowOf e) i)
            (childPortEquiv G pk i _ (Sum.inl ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)))
      left_inv := fun ⟨xBits, yBits⟩ => by
        refine Prod.ext (funext fun e => ?_) (funext fun e => ?_) <;> simp [fBits]
      right_inv := fun bits => by
        funext g pe
        dsimp only [fBits]
        cases hp : (childPortEquiv G pk i g).symm pe with
        | inl e =>
          have hpe : pe = childPortEquiv G pk i g (Sum.inl e) :=
            ((Equiv.apply_symm_apply (childPortEquiv G pk i g) pe).symm.trans
              (congrArg (childPortEquiv G pk i g) hp))
          have hg : pk.symRow (G.rowOf e.1) i = g := (Finset.mem_filter.mp e.2).2
          have haux : ∀ (g1 g2 : Fin r) (h : g1 = g2) (e0 : Fin G.M)
              (h1 : e0 ∈ childRowPortsG G pk i g1) (h2 : e0 ∈ childRowPortsG G pk i g2),
              bits g1 (childPortEquiv G pk i g1 (Sum.inl ⟨e0, h1⟩)) =
                bits g2 (childPortEquiv G pk i g2 (Sum.inl ⟨e0, h2⟩)) := by
            rintro g1 _ rfl e0 h1 h2; rfl
          rw [hpe]
          exact haux _ g hg e.1 _ e.2
        | inr e =>
          have hpe : pe = childPortEquiv G pk i g (Sum.inr e) :=
            ((Equiv.apply_symm_apply (childPortEquiv G pk i g) pe).symm.trans
              (congrArg (childPortEquiv G pk i g) hp))
          have hg : pk.symCol (G.colOf e.1) i = g := (Finset.mem_filter.mp e.2).2
          have haux : ∀ (g1 g2 : Fin r) (h : g1 = g2) (e0 : Fin G.M)
              (h1 : e0 ∈ childColPortsG G pk i g1) (h2 : e0 ∈ childColPortsG G pk i g2),
              bits g1 (childPortEquiv G pk i g1 (Sum.inr ⟨e0, h1⟩)) =
                bits g2 (childPortEquiv G pk i g2 (Sum.inr ⟨e0, h2⟩)) := by
            rintro g1 _ rfl e0 h1 h2; rfl
          rw [hpe]
          exact haux _ g hg e.1 _ e.2 }
  have hfBits_inl : ∀ (xBits yBits : Fin G.M → Bool) (g : Fin r)
      (e : {e : Fin G.M // e ∈ childRowPortsG G pk ⟨intVal 2 t, hi⟩ g}),
      fBits (xBits, yBits) g (childPortEquiv G pk ⟨intVal 2 t, hi⟩ g (Sum.inl e)) = yBits e.1 :=
    fun xBits yBits g e => by simp only [fBits, i, Equiv.symm_apply_apply]
  have hfBits_inr : ∀ (xBits yBits : Fin G.M → Bool) (g : Fin r)
      (e : {e : Fin G.M // e ∈ childColPortsG G pk ⟨intVal 2 t, hi⟩ g}),
      fBits (xBits, yBits) g (childPortEquiv G pk ⟨intVal 2 t, hi⟩ g (Sum.inr e)) = xBits e.1 :=
    fun xBits yBits g e => by simp only [fBits, i, Equiv.symm_apply_apply]
  have hRHS_expand :
      ∏ g : Fin r, (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).weightedZ =
        ∑ xy : (Fin G.M → Bool) × (Fin G.M → Bool),
          ∏ g : Fin r,
            (∏ u : Fin (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).nRow,
                D.canonLift (P1 := P1) ((buildChildBTN G pk ht hi hP1 hPP1 ζq g β).rowVal u
                  (fun pe => fBits xy g pe.1))) *
            (∏ pkt : Fin (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).nCol,
                D.canonLift (P1 := P1) ((buildChildBTN G pk ht hi hP1 hPP1 ζq g β).colVal pkt
                  (fun pe => fBits xy g pe.1))) := by
    have hchildZ : ∀ g : Fin r,
        (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).weightedZ =
          ∑ bits : Fin (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).M → Bool,
            (∏ u : Fin (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).nRow,
                D.canonLift (P1 :=
                  P1) ((buildChildBTN G pk ht hi hP1 hPP1 ζq g β).rowVal u (fun pe => bits pe.1))) *
            (∏ pkt : Fin (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).nCol,
                D.canonLift (P1 :=
                  P1) ((buildChildBTN G pk ht hi hP1 hPP1 ζq g β).colVal pkt (fun pe => bits pe.1)))
                    := by
      intro g
      unfold WeightedBTN.weightedZ WeightedBTN.rawWeightedZ WeightedBTN.rawWeightedZAt
      change 1 * _ = _
      rw [one_mul]
    simp_rw [hchildZ]
    rw [Fintype.prod_sum, ← Equiv.sum_comp eqBits]
    rfl
  rw [hRHS_expand]
  refine Finset.sum_congr rfl (fun ⟨xBits, yBits⟩ _ => ?_)
  -- Factor old row/col vertex products over `g : Fin r`.
  have hRowFactor :
      (∏ u : Fin G.nRow, D.canonLift (P1 := P1) (G.rowVal u (fun e => yBits e.1))) *
      (∏ v : Fin G.nCol, D.canonLift (P1 := P1) (G.colVal v (fun e => xBits e.1))) =
        ∏ g : Fin r, ∏ u : Fin (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).nRow,
          D.canonLift (P1 := P1) ((buildChildBTN G pk ht hi hP1 hPP1 ζq g β).rowVal u
            (fun pe => fBits (xBits, yBits) g pe.1)) := by
    have hfibR := Finset.prod_fiberwise_of_maps_to
      (g := fun u : Fin G.nRow => pk.symRow u i)
      (s := (Finset.univ : Finset (Fin G.nRow))) (t := (Finset.univ : Finset (Fin r)))
      (fun _ _ => Finset.mem_univ _)
      (fun u => D.canonLift (P1 := P1) (G.rowVal u (fun e => yBits e.1)))
    have hfibC := Finset.prod_fiberwise_of_maps_to
      (g := fun v : Fin G.nCol => pk.symCol v i)
      (s := (Finset.univ : Finset (Fin G.nCol))) (t := (Finset.univ : Finset (Fin r)))
      (fun _ _ => Finset.mem_univ _)
      (fun v => D.canonLift (P1 := P1) (G.colVal v (fun e => xBits e.1)))
    rw [← hfibR, ← hfibC, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun g _ => ?_)
    change (∏ u ∈ childOldRowG G pk i g, D.canonLift (P1 := P1) (G.rowVal u (fun e => yBits e.1))) *
      (∏ v ∈ childOldColG G pk i g, D.canonLift (P1 := P1) (G.colVal v (fun e => xBits e.1))) = _
    rw [← Finset.prod_attach (childOldRowG G pk i g), ← Finset.prod_attach (childOldColG G pk i g)]
    symm
    change ∏ u : Fin ((childOldRowG G pk i g).card + (childOldColG G pk i g).card),
        D.canonLift (P1 := P1) ((buildChildBTN G pk ht hi hP1 hPP1 ζq g β).rowVal u
          (fun pe => fBits (xBits, yBits) g pe.1)) = _
    rw [← Equiv.prod_comp (childVertEquiv G pk i g), Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl (fun uR _ => ?_)
      dsimp only [buildChildBTN]
      generalize h : (childVertEquiv G pk ⟨intVal 2 t, hi⟩ g).symm
        (childVertEquiv G pk i g (Sum.inl uR)) = x
      have hx : x = Sum.inl uR := by
        rw [← h]; exact Equiv.symm_apply_apply (childVertEquiv G pk ⟨intVal 2 t, hi⟩ g) (Sum.inl uR)
      subst hx
      simp only [hfBits_inl]
    · refine Finset.prod_congr rfl (fun uC _ => ?_)
      dsimp only [buildChildBTN]
      generalize h : (childVertEquiv G pk ⟨intVal 2 t, hi⟩ g).symm
        (childVertEquiv G pk i g (Sum.inr uC)) = x
      have hx : x = Sum.inr uC := by
        rw [← h]; exact Equiv.symm_apply_apply (childVertEquiv G pk ⟨intVal 2 t, hi⟩ g) (Sum.inr uC)
      subst hx
      simp only [hfBits_inr]
  -- Factor packet `extractCoeff` and source-mode `L_Z^beta_Z` products over `(g, pkt)`.
  have hPktFactor :
      (∏ pg : Fin pk.numPkts × Fin r,
          extractCoeff
            (pktLocTerm G pk P1 t hi ζq pg.1 pg.2
              (fun e' => xBits e'.1) (fun e' => yBits e'.1))
            (pktModeCoeff G pk ht hi hP1 ζq pg.1 pg.2 (fun e' => yBits e'.1))
            (fun m => (β (pg.1, m.1.1, m.1.2)).val)) *
      (∏ m : GlobalMode pk.numPkts (intVal 2 t) P1,
          (modeLinForm D P1 pk i m.1 m.2.1 m.2.2 xBits) ^ (β m).val) =
        ∏ g : Fin r, ∏ pkt : Fin (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).nCol,
          D.canonLift (P1 := P1) ((buildChildBTN G pk ht hi hP1 hPP1 ζq g β).colVal pkt
            (fun pe => fBits (xBits, yBits) g pe.1)) := by
    have hcl_id : ∀ x : D.UnramQuot P1, D.canonLift (P0 := P1) (P1 := P1) x = x := fun x => by
      simpa [D.reduceQuot_refl] using D.reduceQuot_canonLift hP1 le_rfl x
    have hfib_src := Finset.prod_fiberwise_of_maps_to
      (g := fun m : GlobalMode pk.numPkts (intVal 2 t) P1 => (modeSource pk.pktPair i m.1 m.2.1,
        m.1))
      (s := (Finset.univ : Finset (GlobalMode pk.numPkts (intVal 2 t) P1)))
      (t := (Finset.univ : Finset (Fin r × Fin pk.numPkts)))
      (fun _ _ => Finset.mem_univ _)
      (fun m => (modeLinForm D P1 pk i m.1 m.2.1 m.2.2 xBits) ^ (β m).val)
    rw [Fintype.prod_prod_type_right, ← hfib_src, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun g _ => ?_)
    rw [← Finset.prod_mul_distrib]
    change ∏ pkt : Fin pk.numPkts, _ = ∏ pkt : Fin pk.numPkts, _
    refine Finset.prod_congr rfl (fun pkt _ => ?_)
    dsimp only [buildChildBTN]
    rw [hcl_id]
    congr 1
    · simp only [hfBits_inl, hfBits_inr]
    · let srcSet := Finset.univ.filter (fun p : Fin (2 ^ (i.val + 1)) × Fin (P1 - 1) =>
        modeSource pk.pktPair i pkt p.1 = g)
      let eSrc : {p // p ∈ srcSet} ≃
          {m : GlobalMode pk.numPkts (intVal 2 t) P1 //
            m ∈ Finset.univ.filter (fun m => (modeSource pk.pktPair i m.1 m.2.1, m.1) =
              (g, pkt))} :=
        { toFun := fun p => ⟨(pkt, p.1.1, p.1.2), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Prod.ext (Finset.mem_filter.mp p.2).2 rfl⟩⟩
          invFun := fun m => ⟨(m.1.2.1, m.1.2.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h := (Finset.mem_filter.mp m.2).2
            have hp : m.1.1 = pkt := congrArg Prod.snd h
            have hg : modeSource pk.pktPair i m.1.1 m.1.2.1 = g := congrArg Prod.fst h
            simpa [hp] using hg⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun m => by
            apply Subtype.ext
            have hp : m.1.1 = pkt := congrArg Prod.snd (Finset.mem_filter.mp m.2).2
            exact Prod.ext hp.symm rfl }
      have hLHS_src :
          ∏ m ∈ Finset.univ.filter (fun m : GlobalMode pk.numPkts (intVal 2 t) P1 =>
              (modeSource pk.pktPair i m.1 m.2.1, m.1) = (g, pkt)),
            (modeLinForm D P1 pk i m.1 m.2.1 m.2.2 xBits) ^ (β m).val =
          ∏ p ∈ srcSet.attach,
            (modeLinForm D P1 pk i pkt p.1.1 p.1.2 xBits) ^ (β (pkt, p.1.1, p.1.2)).val := by
        rw [← Finset.prod_attach (Finset.univ.filter _)]
        exact (Equiv.prod_comp eSrc (fun m =>
          (modeLinForm D P1 pk i m.1.1 m.1.2.1 m.1.2.2 xBits) ^ (β m.1).val)).symm
      rw [hLHS_src]
      change _ = ∏ m ∈ srcSet, _
      rw [← Finset.prod_attach srcSet]
      refine Finset.prod_congr rfl (fun p _ => ?_)
      congr 1
      have hp_src : modeSource pk.pktPair i pkt p.1.1 = g := (Finset.mem_filter.mp p.2).2
      dsimp only [modeLinForm]
      simp only [hfBits_inr]
      split_ifs with heq
      · rfl
      · rw [Finset.sum_attach (childPktCols G pk i pkt g)
          (fun e' => if tileBase i.val (pk.edgeSlot e').val = p.1.1.val ∧ xBits e' then
            ((tileIdx i.val (pk.edgeSlot e').val : ℕ) : D.UnramQuot P1) ^ p.1.2.val else 0)]
        have hite : ∀ e' : Fin G.M,
            (if tileBase i.val (pk.edgeSlot e').val = p.1.1.val ∧ xBits e' then
              ((tileIdx i.val (pk.edgeSlot e').val : ℕ) : D.UnramQuot P1) ^ p.1.2.val else 0) =
            if tileBase i.val (pk.edgeSlot e').val = p.1.1.val then
              (if xBits e' then
                ((tileIdx i.val (pk.edgeSlot e').val : ℕ) : D.UnramQuot P1) ^ p.1.2.val
              else 0)
            else 0 := by
              intro e'
              by_cases h1 : tileBase i.val (pk.edgeSlot e').val = p.1.1.val
              · by_cases h2 : xBits e' = true <;> simp [h1, h2]
              · simp [h1]
        have hRHS_filt : ∑ x ∈ childPktCols G pk i pkt g,
            (if tileBase i.val (pk.edgeSlot x).val = p.1.1.val ∧ xBits x = true then
              ((tileIdx i.val (pk.edgeSlot x).val : ℕ) : D.UnramQuot P1) ^ p.1.2.val else 0) =
            ∑ x ∈ (childPktCols G pk i pkt g).filter
                (fun e' => tileBase i.val (pk.edgeSlot e').val = p.1.1.val),
              if xBits x = true then
                ((tileIdx i.val (pk.edgeSlot x).val : ℕ) : D.UnramQuot P1) ^ p.1.2.val
              else 0 := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl (fun e' _ => hite e')
        rw [hRHS_filt]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext e'
        simp only [childPktCols, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hpkt, htb⟩
          have hcol_g : pk.symCol (G.colOf e') i = g := by
            have h1 := pk.edge_colSym_eq e' i
            rw [hpkt] at h1
            rw [h1, ← hp_src]
            unfold pktColSym modeSource
            rw [← testBit_tileBase i.val (pk.edgeSlot e').val, htb]
          exact ⟨⟨hpkt, hcol_g⟩, htb⟩
        · rintro ⟨⟨hpkt, _⟩, htb⟩
          exact ⟨hpkt, htb⟩
  rw [hRowFactor, hPktFactor, ← Finset.prod_mul_distrib]

end ChildConstruction

/-- Concrete non-degenerate intended-domain witness: embedding a 1-edge unconstrained `BTN` into
`WeightedBTN D 2` preserves `Z = 2`! -/
private example (D : UnramData 2) :
    let G : BTN :=
      { V := Bool
        E := Unit
        src := fun _ => false
        dst := fun _ => true
        bipartite := id
        vertexPred := fun _ _ => true }
    let hBip : G.IsProperTwoColoring := fun _ => by change false ≠ true; decide
    (ofBTN D (P := 2) (by norm_num) G hBip).weightedZ = (2 : D.UnramQuot 2) := by
  intro G hBip
  rw [ofBTN_weightedZ D (by norm_num) G hBip]
  have hZ : G.Z = 2 := by
    unfold BTN.Z
    simp [G]
  rw [hZ, Nat.cast_ofNat]

end Papers.unconditional_subexp_factoring.ChildFactorization
