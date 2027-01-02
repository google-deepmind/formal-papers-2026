module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Lenzen, Lena Weis, "Tropical
   $k$-means clustering for phylogenetic trees", arXiv:2602.24095,
   https://arxiv.org/abs/2602.24095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_24095.ThickeningAndOutlook
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Refutation of the epsilon-Bergman thickening question

This module proves that the raw epsilon-ultrametric condition is not invariant under adding a
constant, records the vacuous low-cardinality case, and constructs a four-taxon witness refuting
both alternatives in `EpsBergmanThickeningQuestion`.

The witness uses two disjoint edges `e02` and `e13`. The point `witnessX` and the point
`witnessY` belong to the thickening, while their tropical combination `witnessZ` does not. The
tropical hull of the two points has vector span of dimension at most two, so the same witness also
refutes the bounded-dimensionality alternative.
-/

public section

namespace Papers.arxiv_2602_24095

open PhylogeneticTree Tropical Tropical.TropicalTorus

/-! ### Elementary edge and scalar lemmas -/
private lemma mkPair_val_eq {X : Type*} [DecidableEq X] {a b : X} (h : a ≠ b) :
    (TaxonPair.mkPair h).val = ({a, b} : Finset X) := by
  simp

private lemma not_mem_pair {X : Type*} [DecidableEq X] {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) :
    a ∉ ({b, c} : Finset X) := by
  simp [hab, hac]

private lemma triple_edges_ne {X : Type*} [DecidableEq X] {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    TaxonPair.mkPair hab ≠ TaxonPair.mkPair hac ∧
      TaxonPair.mkPair hab ≠ TaxonPair.mkPair hbc ∧
      TaxonPair.mkPair hac ≠ TaxonPair.mkPair hbc := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hv := congrArg Subtype.val h
    rw [mkPair_val_eq, mkPair_val_eq] at hv
    have hb : b ∈ ({a, c} : Finset X) := by
      rw [← hv]
      simp
    exact not_mem_pair hab.symm hbc hb
  · intro h
    have hv := congrArg Subtype.val h
    rw [mkPair_val_eq, mkPair_val_eq] at hv
    have ha : a ∈ ({b, c} : Finset X) := by
      rw [← hv]
      simp
    exact not_mem_pair hab hac ha
  · intro h
    have hv := congrArg Subtype.val h
    rw [mkPair_val_eq, mkPair_val_eq] at hv
    have ha : a ∈ ({b, c} : Finset X) := by
      rw [← hv]
      simp
    exact not_mem_pair hab hac ha
open Classical in
private lemma four_edge_facts {X : Type*} {a b c d : X} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    TaxonPair.mkPair hac ≠ TaxonPair.mkPair hbd ∧
      TaxonPair.mkPair hab ≠ TaxonPair.mkPair hac := by
  have _ : a ≠ d := had
  refine ⟨?_, ?_⟩
  · intro h
    have hv := congrArg Subtype.val h
    rw [mkPair_val_eq, mkPair_val_eq] at hv
    have hc : c ∈ ({b, d} : Finset X) := by
      rw [← hv]
      simp
    exact not_mem_pair hbc.symm hcd hc
  · intro h
    have hv := congrArg Subtype.val h
    rw [mkPair_val_eq, mkPair_val_eq] at hv
    have hb : b ∈ ({a, c} : Finset X) := by
      rw [← hv]
      simp
    exact not_mem_pair hab.symm hbc hb
private lemma epsIneq_swap_left {ε x y z : ℝ}
    (h : (1 - ε) * max x (max y z) ≤ midThree x y z) :
    (1 - ε) * max y (max x z) ≤ midThree y x z := by
  rw [midThree_def] at h ⊢
  rw [max_left_comm y x z, min_left_comm y x z]
  linarith
private lemma epsIneq_swap_right {ε x y z : ℝ}
    (h : (1 - ε) * max x (max y z) ≤ midThree x y z) :
    (1 - ε) * max x (max z y) ≤ midThree x z y := by
  rw [midThree_def] at h ⊢
  rw [max_comm y z, min_comm y z] at h
  linarith

private lemma eps_const_ineq {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) :
    (1 - ε) * max r (max r r) ≤ midThree r r r := by
  rw [midThree_def]
  simp only [max_self, min_self]
  have hmul : 0 ≤ ε * r := mul_nonneg hε.le hr
  linarith

private lemma eps_spike_ineq {ε : ℝ} (hε : 0 < ε) :
    (1 - ε) * max 1 (max (1 - ε / 2) (1 - ε / 2)) ≤
      midThree 1 (1 - ε / 2) (1 - ε / 2) := by
  rw [midThree_def]
  simp only [max_self, min_self]
  rw [max_eq_left (by linarith), min_eq_right (by linarith)]
  linarith
private lemma epsY_ineq {ε : ℝ} (hε : 0 < ε) :
    (1 - ε) * max (1 + ε / 2) (max 1 1) ≤ midThree (1 + ε / 2) 1 1 := by
  rw [midThree_def]
  simp only [max_self, min_self]
  rw [max_eq_left (by linarith), min_eq_right (by linarith)]
  calc
    (1 - ε) * (1 + ε / 2) = 1 - ε / 2 - ε * ε / 2 := by ring
    _ ≤ 1 := by
      have hsq : 0 ≤ ε * ε := mul_self_nonneg ε
      linarith
    _ = 1 + ε / 2 + 1 + 1 - (1 + ε / 2) - 1 := by ring

private lemma epsH_ineq {ε : ℝ} (hε : 0 < ε) :
    (1 - ε) * max 0 (max 1 1) ≤ midThree 0 1 1 := by
  rw [midThree_def]
  simp only [max_self, min_self]
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  linarith
private lemma other_edge_ne_e13 {X : Type*} {e02 e13 p q : TaxonPair X}
    (hne : e02 = e13) (hp : p = e02) (hpq : p ≠ q) : q ≠ e13 := by
  intro hq
  exact hpq (hp.trans (hne.trans hq.symm))

/-! ### Shift non-invariance and low cardinality -/
private lemma raw_single_spike {X : Type*} [DecidableEq X] {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε < 1) (e : TaxonPair X) :
    IsRawEpsUltrametric ε (fun p ↦ if p = e then 1 else 1 - ε / 2) := by
  rw [isRawEpsUltrametric_iff]
  intro u v w huv huw hvw
  have hne := triple_edges_ne huv huw hvw
  by_cases hU : TaxonPair.mkPair huv = e
  · by_cases hV : TaxonPair.mkPair huw = e
    · exact False.elim (hne.1 (hU.trans hV.symm))
    · by_cases hW : TaxonPair.mkPair hvw = e
      · exact False.elim (hne.2.1 (hU.trans hW.symm))
      · simp only [hU, hV, hW, ↓reduceIte]
        exact eps_spike_ineq h0
  · by_cases hV : TaxonPair.mkPair huw = e
    · by_cases hW : TaxonPair.mkPair hvw = e
      · exact False.elim (hne.2.2 (hV.trans hW.symm))
      · simp only [hU, hV, hW, ↓reduceIte]
        exact epsIneq_swap_left (eps_spike_ineq h0)
    · by_cases hW : TaxonPair.mkPair hvw = e
      · simp only [hU, hV, hW, ↓reduceIte]
        exact epsIneq_swap_right (epsIneq_swap_left (eps_spike_ineq h0))
      · simp only [hU, hV, hW, ↓reduceIte]
        exact eps_const_ineq h0 (by linarith)
/-- The raw epsilon-ultrametric condition is not invariant under adding a constant once at least
three taxa and an epsilon in `(0,1)` are available. -/
theorem not_isRawEpsUltrametric_shift_invariant {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ (x : TaxonPair X → ℝ) (c : ℝ), IsRawEpsUltrametric ε x ∧
      ¬ IsRawEpsUltrametric ε (fun p ↦ x p + c) := by
  obtain ⟨a, b, t, hab, hat, hbt⟩ :=
    Fintype.two_lt_card_iff.mp (by omega : 2 < Fintype.card X)
  let e := TaxonPair.mkPair hab
  let u := 1 - ε / 2
  refine ⟨fun p ↦ if p = e then 1 else u, -1, raw_single_spike h0 h1 e, ?_⟩
  intro hraw
  rw [isRawEpsUltrametric_iff] at hraw
  have hne := triple_edges_ne hab hat hbt
  have h := hraw a b t hab hat hbt
  have hU : TaxonPair.mkPair hab = e := rfl
  have hV : TaxonPair.mkPair hat ≠ e := by
    intro hEq
    exact hne.1 (hU.trans hEq.symm)
  have hW : TaxonPair.mkPair hbt ≠ e := by
    intro hEq
    exact hne.2.1 (hU.trans hEq.symm)
  simp only [hU, hV, hW, ↓reduceIte] at h
  rw [midThree_def] at h
  simp only [max_self, min_self] at h
  have hu : u + -1 < 1 + -1 := by
    dsimp only [u]
    linarith
  rw [max_eq_left hu.le, min_eq_right hu.le] at h
  dsimp only [u] at h
  linarith

private lemma no_three_taxa_of_card_le_two {X : Type*} [Fintype X]
    (hX : Fintype.card X ≤ 2) {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    False := by
  have h := Fintype.two_lt_card_iff.mpr ⟨a, b, c, hab, hac, hbc⟩
  omega
private lemma isMaxTropConvex_epsBergmanThickening_of_card_le_two {X : Type*} [Fintype X]
    [DecidableEq X] (hX : Fintype.card X ≤ 2) (ε : ℝ) :
    IsMaxTropConvex (epsBergmanThickening X ε) := by
  by_cases hpair : Nonempty (TaxonPair X)
  · have hset : epsBergmanThickening X ε = Set.univ := by
      ext q
      simp only [mem_epsBergmanThickening_iff, Set.mem_univ, iff_true]
      refine ⟨hpair, ?_⟩
      rw [isRawEpsUltrametric_iff]
      intro a b c hab hac hbc
      exact False.elim (no_three_taxa_of_card_le_two hX hab hac hbc)
    rw [hset]
    simp [IsMaxTropConvex]
  · have hset : epsBergmanThickening X ε = ∅ := by
      ext q
      rw [mem_epsBergmanThickening_iff]
      constructor
      · rintro ⟨h, _⟩
        exact hpair h
      · intro hq
        exact False.elim (Set.notMem_empty q hq)
    rw [hset]
    simp [IsMaxTropConvex]

/-- Taxon sets with at most two taxa satisfy the thickening question for the vacuous reason that
there are no triples of pairwise distinct taxa. -/
theorem epsBergmanThickeningQuestion_of_card_le_two {X : Type*} [Fintype X] [DecidableEq X]
    (hX : Fintype.card X ≤ 2) : EpsBergmanThickeningQuestion X := by
  rw [epsBergmanThickeningQuestion_def]
  refine Or.inl ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  exact isMaxTropConvex_epsBergmanThickening_of_card_le_two hX (1 / 2)

/-! ### The four-taxon witness -/

/-- Indicator of the complement of `e13`. -/
def witnessVecH {X : Type*} [DecidableEq X] (e13 : TaxonPair X) : TaxonPair X → ℝ :=
  fun p ↦ if p = e13 then 0 else 1

/-- Indicator of `e02`. -/
def witnessVecE {X : Type*} [DecidableEq X] (e02 : TaxonPair X) : TaxonPair X → ℝ :=
  fun p ↦ if p = e02 then 1 else 0

/-- The zero representative used as the first point of the witness. -/
def witnessX {X : Type*} : TaxonPair X → ℝ := 0
/-- The second point of the witness, with value `1 + ε / 2` on `e02`, value `0` on `e13`,
and value `1` on every other edge. -/
noncomputable def witnessY {X : Type*} [DecidableEq X] (e02 e13 : TaxonPair X) (ε : ℝ) :
    TaxonPair X → ℝ :=
  fun p ↦ witnessVecH e13 p + (ε / 2) * witnessVecE e02 p
/-- The tropical combination produced by the two witness points. -/
noncomputable def witnessZ {X : Type*} [DecidableEq X] (e02 : TaxonPair X) (ε : ℝ) :
    TaxonPair X → ℝ :=
  fun p ↦ (ε / 4) * witnessVecE e02 p
/-- The zero witness point belongs to every epsilon-thickening. -/
theorem witnessX_mem_epsBergmanThickening {X : Type*} [Fintype X] [DecidableEq X]
    [Nonempty (TaxonPair X)] {ε : ℝ} :
    TropicalTorus.mk (witnessX (X := X)) ∈ epsBergmanThickening X ε := by
  rw [mem_epsBergmanThickening_iff]
  refine ⟨inferInstance, ?_⟩
  have hzero : minZeroRep (TropicalTorus.mk (witnessX (X := X))) = witnessX := by
    apply minZeroRep_eq_of_nonneg_of_exists_zero
    · intro p
      simp [witnessX]
    · obtain ⟨p⟩ := ‹Nonempty (TaxonPair X)›
      exact ⟨p, by simp [witnessX]⟩
  rw [hzero, isRawEpsUltrametric_iff]
  intro a b c _ _ _
  rw [midThree_def]
  simp [witnessX]
/-- The displayed representative of `witnessY` is already minimum-zero normalized. -/
theorem witnessY_minZeroRep {X : Type*} [Fintype X] [DecidableEq X]
    [Nonempty (TaxonPair X)] {e02 e13 : TaxonPair X} (hne : e02 ≠ e13) {ε : ℝ} (h0 : 0 < ε) :
    minZeroRep (TropicalTorus.mk (witnessY e02 e13 ε)) = witnessY e02 e13 ε := by
  have _ : 0 < ε := h0
  apply minZeroRep_eq_of_nonneg_of_exists_zero
  · intro p
    dsimp only [witnessY, witnessVecH, witnessVecE]
    split_ifs <;> linarith
  · refine ⟨e13, ?_⟩
    simp only [witnessY, witnessVecH, witnessVecE, hne.symm, ↓reduceIte, mul_zero, add_zero]
private lemma witnessY_ineq_e02 {X : Type*} [DecidableEq X] {a b c d : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {ε : ℝ} (h0 : 0 < ε) {u v w : X} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (h : TaxonPair.mkPair huv = TaxonPair.mkPair hac ∨
      TaxonPair.mkPair huw = TaxonPair.mkPair hac ∨
      TaxonPair.mkPair hvw = TaxonPair.mkPair hac) :
    (1 - ε) * max (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε
        (TaxonPair.mkPair huv))
      (max (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε
          (TaxonPair.mkPair huw))
        (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε (TaxonPair.mkPair hvw))) ≤
      midThree (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε
          (TaxonPair.mkPair huv))
        (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε (TaxonPair.mkPair huw))
        (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε (TaxonPair.mkPair hvw)) := by
  have kE : TaxonPair.mkPair hac ≠ TaxonPair.mkPair hbd := by
    intro hEq
    have hv := congrArg Subtype.val hEq
    rw [mkPair_val_eq, mkPair_val_eq] at hv
    have hc : c ∈ ({b, d} : Finset X) := by
      rw [← hv]
      simp
    exact not_mem_pair hbc.symm hcd hc
  have hdisj : ∀ {p q : X} (hpq : p ≠ q),
      p ∈ ({a, c} : Finset X) ∨ q ∈ ({a, c} : Finset X) →
      TaxonPair.mkPair hpq ≠ TaxonPair.mkPair hbd := by
    intro p q hpq hp heq
    have hv := congrArg Subtype.val heq
    rw [mkPair_val_eq, mkPair_val_eq] at hv
    have hpbd : p ∈ ({b, d} : Finset X) := by
      rw [← hv]
      simp
    have hqbd : q ∈ ({b, d} : Finset X) := by
      rw [← hv]
      simp
    rcases hp with hp | hq
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact not_mem_pair hab had hpbd
      · exact not_mem_pair hbc.symm hcd hpbd
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact not_mem_pair hab had hqbd
      · exact not_mem_pair hbc.symm hcd hqbd
  have hne := triple_edges_ne huv huw hvw
  rcases h with hU | hV | hW
  · have hmem : u ∈ ({a, c} : Finset X) ∧ v ∈ ({a, c} : Finset X) := by
      have hv := congrArg Subtype.val hU
      rw [mkPair_val_eq, mkPair_val_eq] at hv
      constructor
      · rw [← hv]
        simp
      · rw [← hv]
        simp
    have hV0 : TaxonPair.mkPair huw ≠ TaxonPair.mkPair hac := by
      rw [← hU]
      exact hne.1.symm
    have hW0 : TaxonPair.mkPair hvw ≠ TaxonPair.mkPair hac := by
      rw [← hU]
      exact hne.2.1.symm
    have kU : TaxonPair.mkPair huv ≠ TaxonPair.mkPair hbd :=
      hdisj huv (Or.inl hmem.1)
    have kV : TaxonPair.mkPair huw ≠ TaxonPair.mkPair hbd :=
      hdisj huw (Or.inl hmem.1)
    have kW : TaxonPair.mkPair hvw ≠ TaxonPair.mkPair hbd :=
      hdisj hvw (Or.inl hmem.2)
    have yU : witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε
        (TaxonPair.mkPair huv) = 1 + ε / 2 := by
      simp only [witnessY, witnessVecH, witnessVecE, hU, kE, ↓reduceIte, mul_one]
    have yV : witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε
        (TaxonPair.mkPair huw) = 1 := by
      simp only [witnessY, witnessVecH, witnessVecE, hV0, kV, ↓reduceIte,
        mul_zero, add_zero]
    have yW : witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε
        (TaxonPair.mkPair hvw) = 1 := by
      simp only [witnessY, witnessVecH, witnessVecE, hW0, kW, ↓reduceIte,
        mul_zero, add_zero]
    rw [yU, yV, yW]
    exact epsY_ineq h0
  · have hmem : u ∈ ({a, c} : Finset X) ∧ w ∈ ({a, c} : Finset X) := by
      have hv := congrArg Subtype.val hV
      rw [mkPair_val_eq, mkPair_val_eq] at hv
      constructor
      · rw [← hv]
        simp
      · rw [← hv]
        simp
    have hU0 : TaxonPair.mkPair huv ≠ TaxonPair.mkPair hac := by
      rw [← hV]
      exact hne.1
    have hW0 : TaxonPair.mkPair hvw ≠ TaxonPair.mkPair hac := by
      rw [← hV]
      exact hne.2.2.symm
    have kU : TaxonPair.mkPair huv ≠ TaxonPair.mkPair hbd :=
      hdisj huv (Or.inl hmem.1)
    have kV : TaxonPair.mkPair huw ≠ TaxonPair.mkPair hbd :=
      hdisj huw (Or.inl hmem.1)
    have kW : TaxonPair.mkPair hvw ≠ TaxonPair.mkPair hbd :=
      hdisj hvw (Or.inr hmem.2)
    have yU : witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε
        (TaxonPair.mkPair huv) = 1 := by
      simp only [witnessY, witnessVecH, witnessVecE, hU0, kU, ↓reduceIte,
        mul_zero, add_zero]
    have yV : witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε
        (TaxonPair.mkPair huw) = 1 + ε / 2 := by
      simp only [witnessY, witnessVecH, witnessVecE, hV, kE, ↓reduceIte, mul_one]
    have yW : witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε
        (TaxonPair.mkPair hvw) = 1 := by
      simp only [witnessY, witnessVecH, witnessVecE, hW0, kW, ↓reduceIte,
        mul_zero, add_zero]
    rw [yU, yV, yW]
    exact epsIneq_swap_left (epsY_ineq h0)
  · have hmem : v ∈ ({a, c} : Finset X) ∧ w ∈ ({a, c} : Finset X) := by
      have hv := congrArg Subtype.val hW
      rw [mkPair_val_eq, mkPair_val_eq] at hv
      constructor
      · rw [← hv]
        simp
      · rw [← hv]
        simp
    have hU0 : TaxonPair.mkPair huv ≠ TaxonPair.mkPair hac := by
      rw [← hW]
      exact hne.2.1
    have hV0 : TaxonPair.mkPair huw ≠ TaxonPair.mkPair hac := by
      rw [← hW]
      exact hne.2.2
    have kU : TaxonPair.mkPair huv ≠ TaxonPair.mkPair hbd :=
      hdisj huv (Or.inr hmem.1)
    have kV : TaxonPair.mkPair huw ≠ TaxonPair.mkPair hbd :=
      hdisj huw (Or.inr hmem.2)
    have kW : TaxonPair.mkPair hvw ≠ TaxonPair.mkPair hbd :=
      hdisj hvw (Or.inl hmem.1)
    have yU : witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε
        (TaxonPair.mkPair huv) = 1 := by
      simp only [witnessY, witnessVecH, witnessVecE, hU0, kU, ↓reduceIte,
        mul_zero, add_zero]
    have yV : witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε
        (TaxonPair.mkPair huw) = 1 := by
      simp only [witnessY, witnessVecH, witnessVecE, hV0, kV, ↓reduceIte,
        mul_zero, add_zero]
    have yW : witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε
        (TaxonPair.mkPair hvw) = 1 + ε / 2 := by
      simp only [witnessY, witnessVecH, witnessVecE, hW, kE, ↓reduceIte, mul_one]
    rw [yU, yV, yW]
    exact epsIneq_swap_right (epsIneq_swap_left (epsY_ineq h0))
private lemma witnessY_eq_zero_of_eq_e13 {X : Type*} [DecidableEq X] {e02 e13 p : TaxonPair X}
    (ε : ℝ) (h13 : p = e13) (h02 : e13 ≠ e02) :
    witnessY e02 e13 ε p = 0 := by
  rw [h13]
  simp only [witnessY, witnessVecH, witnessVecE, h02, ↓reduceIte, mul_zero, add_zero]

private lemma witnessY_eq_one_of_ne {X : Type*} [DecidableEq X] {e02 e13 p : TaxonPair X}
    (ε : ℝ) (h13 : p ≠ e13) (h02 : p ≠ e02) :
    witnessY e02 e13 ε p = 1 := by
  simp only [witnessY, witnessVecH, witnessVecE, h13, h02, ↓reduceIte, mul_zero, add_zero]

private lemma witnessY_ineq_no_e02 {X : Type*} [DecidableEq X] {a b c d : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {ε : ℝ} (h0 : 0 < ε) {u v w : X} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hU : TaxonPair.mkPair huv ≠ TaxonPair.mkPair hac)
    (hV : TaxonPair.mkPair huw ≠ TaxonPair.mkPair hac)
    (hW : TaxonPair.mkPair hvw ≠ TaxonPair.mkPair hac) :
    (1 - ε) * max (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε
        (TaxonPair.mkPair huv))
      (max (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε
          (TaxonPair.mkPair huw))
        (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε (TaxonPair.mkPair hvw))) ≤
      midThree (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε
          (TaxonPair.mkPair huv))
        (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε (TaxonPair.mkPair huw))
        (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε (TaxonPair.mkPair hvw)) := by
  have _ : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d :=
    ⟨hab, hac, had, hbc, hbd, hcd⟩
  have hne := triple_edges_ne huv huw hvw
  by_cases kU : TaxonPair.mkPair huv = TaxonPair.mkPair hbd
  · have hE : TaxonPair.mkPair hbd ≠ TaxonPair.mkPair hac := fun h ↦ hU (kU.trans h)
    have yU := witnessY_eq_zero_of_eq_e13 ε kU hE
    have kV : TaxonPair.mkPair huw ≠ TaxonPair.mkPair hbd :=
      fun h ↦ hne.1 (kU.trans h.symm)
    have kW : TaxonPair.mkPair hvw ≠ TaxonPair.mkPair hbd :=
      fun h ↦ hne.2.1 (kU.trans h.symm)
    have yV := witnessY_eq_one_of_ne ε kV hV
    have yW := witnessY_eq_one_of_ne ε kW hW
    rw [yU, yV, yW]
    exact epsH_ineq h0
  · by_cases kV : TaxonPair.mkPair huw = TaxonPair.mkPair hbd
    · have hE : TaxonPair.mkPair hbd ≠ TaxonPair.mkPair hac := fun h ↦ hV (kV.trans h)
      have yV := witnessY_eq_zero_of_eq_e13 ε kV hE
      have kW : TaxonPair.mkPair hvw ≠ TaxonPair.mkPair hbd :=
        fun h ↦ hne.2.2 (kV.trans h.symm)
      have yU := witnessY_eq_one_of_ne ε kU hU
      have yW := witnessY_eq_one_of_ne ε kW hW
      rw [yU, yV, yW]
      exact epsIneq_swap_left (epsH_ineq h0)
    · by_cases kW : TaxonPair.mkPair hvw = TaxonPair.mkPair hbd
      · have hE : TaxonPair.mkPair hbd ≠ TaxonPair.mkPair hac := fun h ↦ hW (kW.trans h)
        have yW := witnessY_eq_zero_of_eq_e13 ε kW hE
        have yU := witnessY_eq_one_of_ne ε kU hU
        have yV := witnessY_eq_one_of_ne ε kV hV
        rw [yU, yV, yW]
        exact epsIneq_swap_right (epsIneq_swap_left (epsH_ineq h0))
      · have yU := witnessY_eq_one_of_ne ε kU hU
        have yV := witnessY_eq_one_of_ne ε kV hV
        have yW := witnessY_eq_one_of_ne ε kW hW
        rw [yU, yV, yW]
        exact eps_const_ineq h0 (by norm_num)
private lemma witnessY_raw {X : Type*} [DecidableEq X] {a b c d : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {ε : ℝ} (h0 : 0 < ε) :
    IsRawEpsUltrametric ε
      (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε) := by
  rw [isRawEpsUltrametric_iff]
  intro u v w huv huw hvw
  by_cases h : TaxonPair.mkPair huv = TaxonPair.mkPair hac ∨
      TaxonPair.mkPair huw = TaxonPair.mkPair hac ∨
      TaxonPair.mkPair hvw = TaxonPair.mkPair hac
  · exact witnessY_ineq_e02 hab hac had hbc hbd hcd h0 huv huw hvw h
  · have hU : TaxonPair.mkPair huv ≠ TaxonPair.mkPair hac := fun hp ↦ h (Or.inl hp)
    have hV : TaxonPair.mkPair huw ≠ TaxonPair.mkPair hac :=
      fun hp ↦ h (Or.inr (Or.inl hp))
    have hW : TaxonPair.mkPair hvw ≠ TaxonPair.mkPair hac :=
      fun hp ↦ h (Or.inr (Or.inr hp))
    exact witnessY_ineq_no_e02 hab hac had hbc hbd hcd h0 huv huw hvw hU hV hW
private lemma witnessY_edges_ne {X : Type*} [DecidableEq X] {a b c d : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    TaxonPair.mkPair hac ≠ TaxonPair.mkPair hbd := by
  have _ : a ≠ d := had
  intro h
  have hv : ({a, c} : Finset X) = {b, d} := by
    rw [← mkPair_val_eq hac, ← mkPair_val_eq hbd]
    exact congrArg (fun t : TaxonPair X ↦ t.val) h
  have ha : a ∈ ({b, d} : Finset X) := by
    rw [← hv]
    simp
  have hb : b ∈ ({a, c} : Finset X) := by
    rw [hv]
    simp
  have hc : c ∈ ({b, d} : Finset X) := by
    rw [← hv]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rcases ha with hab' | had'
  · rcases hb with hba | hbc'
    · exact hab hba.symm
    · exact hbc hbc'
  · rcases hc with hcb | hcd'
    · exact hbc hcb.symm
    · exact hcd hcd'

/-- For four pairwise distinct taxa, the second witness point belongs to the thickening. -/
theorem witnessY_mem_epsBergmanThickening {X : Type*} [Fintype X] [DecidableEq X]
    {a b c d : X} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    TropicalTorus.mk
        (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε) ∈
      epsBergmanThickening X ε := by
  have hε : 0 < ε ∧ ε < 1 := ⟨h0, h1⟩
  have hne : TaxonPair.mkPair hac ≠ TaxonPair.mkPair hbd :=
    witnessY_edges_ne hab hac had hbc hbd hcd
  rw [mem_epsBergmanThickening_iff]
  refine ⟨⟨TaxonPair.mkPair hac⟩, ?_⟩
  rw [@witnessY_minZeroRep X _ _ ⟨TaxonPair.mkPair hac⟩ _ _ hne ε hε.1]
  exact witnessY_raw hab hac had hbc hbd hcd hε.1
private lemma witnessZ_self_value {X : Type*} [DecidableEq X] (e : TaxonPair X) (ε : ℝ) :
    witnessZ e ε e = ε / 4 := by
  simp [witnessZ, witnessVecE]

private lemma witnessZ_other_value {X : Type*} [DecidableEq X] {e p : TaxonPair X} (ε : ℝ)
    (h : p ≠ e) : witnessZ e ε p = 0 := by
  simp [witnessZ, witnessVecE, h]

private lemma witnessZ_nonneg_value {X : Type*} [DecidableEq X] (e : TaxonPair X) {ε : ℝ}
    (h0 : 0 < ε) (p : TaxonPair X) : 0 ≤ witnessZ e ε p := by
  by_cases h : p = e
  · rw [h, witnessZ_self_value e ε]
    linarith
  · rw [witnessZ_other_value ε h]

private lemma witnessZ_spike_violation {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ¬ ((1 - ε) * max 0 (max (ε / 4) 0) ≤ midThree 0 (ε / 4) 0) := by
  have hε : 0 ≤ ε / 4 := by linarith
  have hmaxIn : max (ε / 4) 0 = ε / 4 := max_eq_left hε
  have hmaxOut : max 0 (ε / 4) = ε / 4 := max_eq_right hε
  have hminIn : min (ε / 4) 0 = 0 := min_eq_right hε
  have hmax : max 0 (max (ε / 4) 0) = ε / 4 := by
    rw [hmaxIn, hmaxOut]
  have hmid : midThree 0 (ε / 4) 0 = 0 := by
    rw [midThree_apply, hminIn, min_self, hmaxIn, hmaxOut]
    ring
  rw [hmax, hmid]
  intro h
  have hpos : 0 < (1 - ε) * (ε / 4) := mul_pos (by linarith) (by linarith)
  linarith

/-- For four pairwise distinct taxa, the tropical-combination witness does not belong to the
thickening. -/
theorem witnessZ_not_mem_epsBergmanThickening {X : Type*} [Fintype X] [DecidableEq X]
    {a b c d : X} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    TropicalTorus.mk (witnessZ (TaxonPair.mkPair hac) ε) ∉ epsBergmanThickening X ε := by
  have hne : TaxonPair.mkPair hac ≠ TaxonPair.mkPair hbd :=
    witnessY_edges_ne hab hac had hbc hbd hcd
  have hnn : ∀ i, 0 ≤ witnessZ (TaxonPair.mkPair hac) ε i :=
    fun i ↦ witnessZ_nonneg_value (TaxonPair.mkPair hac) h0 i
  have hzero : ∃ i₀, witnessZ (TaxonPair.mkPair hac) ε i₀ = 0 :=
    ⟨TaxonPair.mkPair hbd, witnessZ_other_value ε hne.symm⟩
  intro hmem
  rw [mem_epsBergmanThickening_iff] at hmem
  rcases hmem with ⟨hI, hraw⟩
  have hmin :
      @minZeroRep (TaxonPair X) _ hI
          (TropicalTorus.mk (witnessZ (TaxonPair.mkPair hac) ε)) =
        witnessZ (TaxonPair.mkPair hac) ε :=
    @minZeroRep_eq_of_nonneg_of_exists_zero (TaxonPair X) _ hI
      (witnessZ (TaxonPair.mkPair hac) ε) hnn hzero
  rw [hmin] at hraw
  rw [isRawEpsUltrametric_iff] at hraw
  have hE := triple_edges_ne hab hac hbc
  have hbad := hraw a b c hab hac hbc
  have hU : witnessZ (TaxonPair.mkPair hac) ε (TaxonPair.mkPair hab) = 0 :=
    witnessZ_other_value ε hE.1
  have hV : witnessZ (TaxonPair.mkPair hac) ε (TaxonPair.mkPair hac) = ε / 4 :=
    witnessZ_self_value (TaxonPair.mkPair hac) ε
  have hW : witnessZ (TaxonPair.mkPair hac) ε (TaxonPair.mkPair hbc) = 0 :=
    witnessZ_other_value ε hE.2.2.symm
  rw [hU, hV, hW] at hbad
  exact witnessZ_spike_violation h0 h1 hbad
private lemma witnessY_eq_at_e02 {X : Type*} [DecidableEq X] {e02 e13 : TaxonPair X}
    (hne : e02 ≠ e13) (ε : ℝ) :
    witnessY e02 e13 ε e02 = 1 + ε / 2 := by
  unfold witnessY witnessVecH witnessVecE
  simp [hne]

/-- Coordinatewise, the tropical combination of `witnessX` and `witnessY` is `witnessZ`. -/
theorem witnessZ_eq_tropComb {X : Type*} [DecidableEq X] {e02 e13 : TaxonPair X}
    (hne : e02 ≠ e13) {ε : ℝ} (h0 : 0 < ε) :
    ∀ p, max (witnessX p + 0) (witnessY e02 e13 ε p + (-1 - ε / 4)) =
      witnessZ e02 ε p := by
  intro p
  by_cases h02 : p = e02
  · rw [h02, witnessY_eq_at_e02 hne ε, witnessZ_self_value]
    change max (0 + 0) ((1 + ε / 2) + (-1 - ε / 4)) = ε / 4
    have harg : (1 + ε / 2) + (-1 - ε / 4) = ε / 4 := by ring
    rw [harg, add_zero]
    exact max_eq_right (by linarith)
  · by_cases h13 : p = e13
    · rw [h13, witnessY_eq_zero_of_eq_e13 ε rfl hne.symm,
        witnessZ_other_value ε hne.symm]
      change max (0 + 0) (0 + (-1 - ε / 4)) = 0
      rw [add_zero]
      exact max_eq_left (by linarith)
    · rw [witnessY_eq_one_of_ne ε h13 h02, witnessZ_other_value ε h02]
      change max (0 + 0) (1 + (-1 - ε / 4)) = 0
      rw [add_zero]
      exact max_eq_left (by linarith)
private lemma witnessY_ne_witnessX {X : Type*} [DecidableEq X] {a b c d : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {ε : ℝ} :
    TropicalTorus.mk (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε) ≠
      TropicalTorus.mk (witnessX (X := X)) := by
  intro h
  obtain ⟨r, hr⟩ := TropicalTorus.mk_eq_mk_iff.mp h
  have h13 : TaxonPair.mkPair hac ≠ TaxonPair.mkPair hbd :=
    witnessY_edges_ne hab hac had hbc hbd hcd
  have h02 : TaxonPair.mkPair hab ≠ TaxonPair.mkPair hac :=
    (triple_edges_ne hab hac hbc).1
  have h12 : TaxonPair.mkPair hab ≠ TaxonPair.mkPair hbd :=
    (triple_edges_ne hab had hbd).2.1
  have hY13 :
      witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε
        (TaxonPair.mkPair hbd) = 0 := by
    by_cases hEq : TaxonPair.mkPair hbd = TaxonPair.mkPair hac
    · exact False.elim (h13 hEq.symm)
    · simp only [witnessY, witnessVecH, witnessVecE, hEq, ↓reduceIte]
      ring
  have hY12 :
      witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε
        (TaxonPair.mkPair hab) = 1 := by
    by_cases hEq13 : TaxonPair.mkPair hab = TaxonPair.mkPair hbd
    · exact False.elim (h12 hEq13)
    · by_cases hEq02 : TaxonPair.mkPair hab = TaxonPair.mkPair hac
      · exact False.elim (h02 hEq02)
      · simp only [witnessY, witnessVecH, witnessVecE, hEq13, hEq02, ↓reduceIte]
        ring
  have h13' := hr (TaxonPair.mkPair hbd)
  have h12' := hr (TaxonPair.mkPair hab)
  rw [hY13] at h13'
  rw [hY12] at h12'
  change 0 - 0 = r at h13'
  change 1 - 0 = r at h12'
  linarith
/-- The witness `witnessZ` belongs to the tropical convex hull of the other two witness points. -/
theorem witnessZ_mem_tropConvexHull {X : Type*} [DecidableEq X] {a b c d : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {ε : ℝ} (h0 : 0 < ε) :
    TropicalTorus.mk (witnessZ (TaxonPair.mkPair hac) ε) ∈
      tropConvexHull
        ({TropicalTorus.mk (witnessX (X := X)),
          TropicalTorus.mk
            (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε)} : Set _) := by
  let S : Set (TropicalTorus (TaxonPair X)) :=
    {TropicalTorus.mk (witnessX (X := X)),
      TropicalTorus.mk (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε)}
  have hx : TropicalTorus.mk (witnessX (X := X)) ∈ tropConvexHull S :=
    subset_tropConvexHull S (Set.mem_insert _ _)
  have hy :
      TropicalTorus.mk (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε) ∈
        tropConvexHull S :=
    subset_tropConvexHull S (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hz :
      TropicalTorus.mk
        (fun p ↦ max (witnessX p + 0)
          (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε p + (-1 - ε / 4))) ∈
        tropConvexHull S :=
    isMaxTropConvex_tropConvexHull S hx hy 0 (-1 - ε / 4)
  have hfun :
      (fun p ↦ max (witnessX p + 0)
        (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε p + (-1 - ε / 4))) =
      witnessZ (TaxonPair.mkPair hac) ε :=
    funext fun p ↦
      witnessZ_eq_tropComb (witnessY_edges_ne hab hac had hbc hbd hcd) h0 p
  exact Eq.mp (congrArg (fun f ↦ TropicalTorus.mk f ∈ tropConvexHull S) hfun) hz

/-! ### The hull is contained in a two-dimensional vector span -/
/-- A vector constant away from `e02` and `e13` has a three-coordinate affine decomposition in
the two indicator vectors. -/
theorem witness_three_level_mem_span {X : Type*} [DecidableEq X]
    {e02 e13 : TaxonPair X} {f : TaxonPair X → ℝ}
    (h : ∃ α β γ : ℝ, ∀ p, f p = α + β * witnessVecH e13 p + γ * witnessVecE e02 p) :
    TropicalTorus.mk f ∈
      Submodule.span ℝ {TropicalTorus.mk (witnessVecH e13),
        TropicalTorus.mk (witnessVecE e02)} := by
  rcases h with ⟨α, β, γ, hf⟩
  have hq : TropicalTorus.mk f =
      β • TropicalTorus.mk (witnessVecH e13) +
        γ • TropicalTorus.mk (witnessVecE e02) := by
    calc
      TropicalTorus.mk f =
          TropicalTorus.mk (β • witnessVecH e13 + γ • witnessVecE e02) := by
        refine TropicalTorus.mk_eq_mk_iff.mpr ⟨α, fun p ↦ ?_⟩
        rw [hf p]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      _ = β • TropicalTorus.mk (witnessVecH e13) +
            γ • TropicalTorus.mk (witnessVecE e02) := by
        rw [map_add, map_smul, map_smul]
  have hH : TropicalTorus.mk (witnessVecH e13) ∈
      Submodule.span ℝ {TropicalTorus.mk (witnessVecH e13),
        TropicalTorus.mk (witnessVecE e02)} :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hE : TropicalTorus.mk (witnessVecE e02) ∈
      Submodule.span ℝ {TropicalTorus.mk (witnessVecH e13),
        TropicalTorus.mk (witnessVecE e02)} :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [hq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ β hH) (Submodule.smul_mem _ γ hE)
private lemma threeLevel_decomp {X : Type*} [DecidableEq X] {e02 e13 p0 : TaxonPair X}
    (hne : e02 ≠ e13) (hp13 : p0 ≠ e13) (hp02 : p0 ≠ e02) {f : TaxonPair X → ℝ}
    (hf : ∀ p q, p ≠ e13 → p ≠ e02 → q ≠ e13 → q ≠ e02 → f p = f q) :
    ∃ α β γ : ℝ, ∀ p, f p = α + β * witnessVecH e13 p + γ * witnessVecE e02 p := by
  refine ⟨f e13, f p0 - f e13, f e02 - f p0, fun p ↦ ?_⟩
  by_cases h13 : p = e13
  · subst p
    simp only [witnessVecH, witnessVecE, hne.symm, ↓reduceIte]
    ring
  · by_cases h02 : p = e02
    · subst p
      simp only [witnessVecH, witnessVecE, hne, ↓reduceIte]
      ring
    · by_cases hp : p = p0
      · subst p
        simp only [witnessVecH, witnessVecE, hp13, hp02, ↓reduceIte]
        ring
      · have hfp := hf p p0 h13 h02 hp13 hp02
        simp only [witnessVecH, witnessVecE, h13, h02, ↓reduceIte]
        linarith
private lemma witnessY_constant_off_edges {X : Type*} [DecidableEq X]
    {e02 e13 p q : TaxonPair X} (hne : e02 ≠ e13) (hp13 : p ≠ e13) (hp02 : p ≠ e02)
    (hq13 : q ≠ e13) (hq02 : q ≠ e02) (ε : ℝ) :
    witnessY e02 e13 ε p = witnessY e02 e13 ε q := by
  have _ : e02 ≠ e13 := hne
  simp only [witnessY, witnessVecH, witnessVecE, hp13, hp02, hq13, hq02,
    ↓reduceIte, mul_zero, add_zero]
/-- Every point in the two-point witness hull lies in the span of the two indicator classes. -/
theorem witnessT_tropConvexHull_subset_span {X : Type*} [DecidableEq X] {a b c d : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ε : ℝ) :
    tropConvexHull
        ({TropicalTorus.mk (witnessX (X := X)),
          TropicalTorus.mk
            (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε)} : Set _) ⊆
      Submodule.span ℝ
        {TropicalTorus.mk (witnessVecH (TaxonPair.mkPair hbd)),
          TropicalTorus.mk (witnessVecE (TaxonPair.mkPair hac))} := by
  classical
  let e02 := TaxonPair.mkPair hac
  let e13 := TaxonPair.mkPair hbd
  have hne : TaxonPair.mkPair hac ≠ TaxonPair.mkPair hbd := by
    intro h
    have hv := congrArg (fun e : TaxonPair X ↦ e.val) h
    rw [mkPair_val_eq hac, mkPair_val_eq hbd] at hv
    have ha : a ∈ ({b, d} : Finset X) := by
      rw [← hv]
      exact Finset.mem_insert_self a {c}
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h | h
    · exact hab h
    · exact had h
  have hp13 : TaxonPair.mkPair hcd ≠ e13 :=
    (triple_edges_ne hbc hbd hcd).2.2.symm
  have hp02 : TaxonPair.mkPair hcd ≠ e02 :=
    (triple_edges_ne hac had hcd).2.1.symm
  intro q hq
  rcases mem_tropConvexHull_iff.mp hq with ⟨T, hT, rep, coeff, hTS, rfl⟩
  have hconst : ∀ t : T, ∀ p r, p ≠ e13 → p ≠ e02 → r ≠ e13 → r ≠ e02 →
      rep t p = rep t r := by
    intro t p r hpe13 hpe02 hre13 hre02
    have ht' := (hTS t).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht'
    rcases ht' with hx | hy
    · obtain ⟨s, hs⟩ :=
        TropicalTorus.mk_eq_mk_iff.mp ((hTS t).2.trans hx)
      have hp := hs p
      have hr := hs r
      have hXp : witnessX p = 0 := rfl
      have hXr : witnessX r = 0 := rfl
      linarith
    · obtain ⟨s, hs⟩ :=
        TropicalTorus.mk_eq_mk_iff.mp ((hTS t).2.trans hy)
      have hp := hs p
      have hr := hs r
      have hY := witnessY_constant_off_edges
        (e02 := e02) (e13 := e13) (p := p) (q := r)
        hne hpe13 hpe02 hre13 hre02 ε
      linarith
  have hTuniv : (Finset.univ : Finset T).Nonempty :=
    Finset.univ_nonempty_iff.mpr hT.to_subtype
  let g : TaxonPair X → ℝ := fun p ↦
    Finset.univ.sup' hTuniv (fun t : T ↦ rep t p + coeff t)
  have hg : ∀ p r, p ≠ e13 → p ≠ e02 → r ≠ e13 → r ≠ e02 → g p = g r := by
    intro p r hpe13 hpe02 hre13 hre02
    refine Finset.sup'_congr hTuniv rfl (fun t _ ↦ ?_)
    rw [hconst t p r hpe13 hpe02 hre13 hre02]
  have hdecomp := threeLevel_decomp
    (e02 := e02) (e13 := e13) (p0 := TaxonPair.mkPair hcd) (f := g)
    hne hp13 hp02 hg
  exact witness_three_level_mem_span hdecomp

private def twoPointCombination {M : Type*} [AddCommGroup M] [Module ℝ M] (u v : M) :
    (Fin 2 → ℝ) →ₗ[ℝ] M where
  toFun c := c 0 • u + c 1 • v
  map_add' c d := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, smul_add, mul_smul, RingHom.id_apply]
private lemma span_pair_le_range {M : Type*} [AddCommGroup M] [Module ℝ M] (u v : M) :
    Submodule.span ℝ ({u, v} : Set M) ≤ LinearMap.range (twoPointCombination u v) := by
  refine Submodule.span_le.mpr ?_
  intro w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl
  · refine ⟨Pi.single 0 1, ?_⟩
    simp [twoPointCombination]
  · refine ⟨Pi.single 1 1, ?_⟩
    simp [twoPointCombination]

private lemma finrank_span_pair_le_two {M : Type*} [AddCommGroup M] [Module ℝ M] (u v : M) :
    Module.finrank ℝ (Submodule.span ℝ ({u, v} : Set M)) ≤ 2 := by
  calc
    Module.finrank ℝ (Submodule.span ℝ ({u, v} : Set M)) ≤
        Module.finrank ℝ (LinearMap.range (twoPointCombination u v)) :=
      Submodule.finrank_mono (span_pair_le_range u v)
    _ ≤ Module.finrank ℝ (Fin 2 → ℝ) := LinearMap.finrank_range_le _
    _ = 2 := by simp

private lemma span_pair_eq_range {M : Type*} [AddCommGroup M] [Module ℝ M] (u v : M) :
    Submodule.span ℝ ({u, v} : Set M) = LinearMap.range (twoPointCombination u v) := by
  refine le_antisymm (span_pair_le_range u v) ?_
  rintro _ ⟨c, rfl⟩
  change c 0 • u + c 1 • v ∈ Submodule.span ℝ ({u, v} : Set M)
  exact add_mem
    (Submodule.smul_mem _ (c 0) (Submodule.subset_span (Or.inl rfl)))
    (Submodule.smul_mem _ (c 1) (Submodule.subset_span (Or.inr rfl)))

private lemma moduleFinite_span_pair {M : Type*} [AddCommGroup M] [Module ℝ M] (u v : M) :
    Module.Finite ℝ (Submodule.span ℝ ({u, v} : Set M)) := by
  rw [span_pair_eq_range u v]
  infer_instance

/-- The vector span of the two-point witness hull has dimension at most two. -/
theorem witnessT_finrank_le_two {X : Type*} [DecidableEq X] {a b c d : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ε : ℝ) :
    Module.finrank ℝ (vectorSpan ℝ
      (tropConvexHull
        ({TropicalTorus.mk (witnessX (X := X)),
          TropicalTorus.mk
            (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε)} : Set _))) ≤ 2 := by
  let A := tropConvexHull
    ({TropicalTorus.mk (witnessX (X := X)),
      TropicalTorus.mk
        (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε)} : Set _)
  let u := TropicalTorus.mk (witnessVecH (TaxonPair.mkPair hbd))
  let v := TropicalTorus.mk (witnessVecE (TaxonPair.mkPair hac))
  have hA : A ⊆ Submodule.span ℝ ({u, v} : Set _) :=
    witnessT_tropConvexHull_subset_span hab hac had hbc hbd hcd ε
  have hv : vectorSpan ℝ A ≤ Submodule.span ℝ ({u, v} : Set _) := by
    rw [vectorSpan_def]
    refine Submodule.span_le.mpr ?_
    intro w hw
    rcases hw with ⟨p, hp, q, hq, rfl⟩
    exact sub_mem (hA hp) (hA hq)
  have : Module.Finite ℝ (Submodule.span ℝ ({u, v} : Set _)) :=
    moduleFinite_span_pair u v
  calc
    Module.finrank ℝ (vectorSpan ℝ A) ≤
        Module.finrank ℝ (Submodule.span ℝ ({u, v} : Set _)) :=
      Submodule.finrank_mono hv
    _ ≤ 2 := finrank_span_pair_le_two u v
private lemma fin_four_pairwise_ne {n : ℕ} (hn : 4 ≤ n) :
    (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ ∧
      (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ ∧
      (⟨0, by omega⟩ : Fin n) ≠ ⟨3, by omega⟩ ∧
      (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ ∧
      (⟨1, by omega⟩ : Fin n) ≠ ⟨3, by omega⟩ ∧
      (⟨2, by omega⟩ : Fin n) ≠ ⟨3, by omega⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro h
    have hval := congrArg Fin.val h
    dsimp at hval
    omega

private lemma exists_four_of_four_le_card {X : Type*} [Fintype X]
    (hX : 4 ≤ Fintype.card X) :
    ∃ a b c d : X, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  let e := Fintype.equivFin X
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := fin_four_pairwise_ne hX
  refine ⟨e.symm ⟨0, by omega⟩, e.symm ⟨1, by omega⟩,
    e.symm ⟨2, by omega⟩, e.symm ⟨3, by omega⟩, ?_⟩
  exact ⟨e.symm.injective.ne h01, e.symm.injective.ne h02,
    e.symm.injective.ne h03, e.symm.injective.ne h12,
    e.symm.injective.ne h13, e.symm.injective.ne h23⟩
private lemma two_point_finset_exists {α : Type*} (px py : α) :
    ∃ T : Finset α, (T : Set α) = ({px, py} : Set α) := by
  classical
  refine ⟨{px, py}, ?_⟩
  ext q
  simp

/-- Every finite taxon set with at least four taxa refutes the thickening question. -/
theorem not_epsBergmanThickeningQuestion_of_four_le_card {X : Type*} [Fintype X]
    [DecidableEq X] (hX : 4 ≤ Fintype.card X) : ¬ EpsBergmanThickeningQuestion X := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd⟩ := exists_four_of_four_le_card hX
  have : Nonempty (TaxonPair X) := ⟨TaxonPair.mkPair hab⟩
  intro hQuestion
  rw [epsBergmanThickeningQuestion_def] at hQuestion
  rcases hQuestion with ⟨ε, h0, h1, hconv⟩ | ⟨_, ε, h0, h1, hdim⟩
  · have hne : TaxonPair.mkPair hac ≠ TaxonPair.mkPair hbd := by
      intro h
      have hval : (TaxonPair.mkPair hac).val = (TaxonPair.mkPair hbd).val :=
        congrArg (fun q : TaxonPair X ↦ q.val) h
      rw [mkPair_val_eq hac, mkPair_val_eq hbd] at hval
      have ha : a ∈ ({a, c} : Finset X) := by simp
      rw [hval] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with hab' | had'
      · exact hab hab'
      · exact had had'
    have hx := witnessX_mem_epsBergmanThickening (X := X) (ε := ε)
    have hy := witnessY_mem_epsBergmanThickening hab hac had hbc hbd hcd h0 h1
    have hz := hconv hx hy 0 (-1 - ε / 4)
    have heq : TropicalTorus.mk
        (fun p ↦ max (witnessX p + 0)
          (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε p +
            (-1 - ε / 4))) =
        TropicalTorus.mk (witnessZ (TaxonPair.mkPair hac) ε) := by
      congr 1
      ext p
      exact witnessZ_eq_tropComb hne h0 p
    rw [heq] at hz
    exact witnessZ_not_mem_epsBergmanThickening hab hac had hbc hbd hcd h0 h1 hz
  · have hx := witnessX_mem_epsBergmanThickening (X := X) (ε := ε)
    have hy := witnessY_mem_epsBergmanThickening hab hac had hbc hbd hcd h0 h1
    let px : TropicalTorus (TaxonPair X) := TropicalTorus.mk witnessX
    let py : TropicalTorus (TaxonPair X) :=
      TropicalTorus.mk (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε)
    obtain ⟨T, hTset⟩ := two_point_finset_exists px py
    have hTsub :
        (T : Set (TropicalTorus (TaxonPair X))) ⊆ epsBergmanThickening X ε := by
      intro q hq
      rw [hTset] at hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl
      · exact hx
      · exact hy
    have hfin : Module.finrank ℝ
        (vectorSpan ℝ (tropConvexHull (T : Set (TropicalTorus (TaxonPair X))))) ≤
        Fintype.card X - 2 := by
      rw [hTset]
      exact (witnessT_finrank_le_two hab hac had hbc hbd hcd ε).trans (by omega)
    have hzh : TropicalTorus.mk (witnessZ (TaxonPair.mkPair hac) ε) ∈
        tropConvexHull (T : Set (TropicalTorus (TaxonPair X))) := by
      rw [hTset]
      exact witnessZ_mem_tropConvexHull hab hac had hbc hbd hcd h0
    exact witnessZ_not_mem_epsBergmanThickening hab hac had hbc hbd hcd h0 h1
      (hdim T hTsub hfin hzh)

/-- The four-taxon specialization of the thickening question is false. -/
theorem not_epsBergmanThickeningQuestion_fin_four : ¬ EpsBergmanThickeningQuestion (Fin 4) :=
  not_epsBergmanThickeningQuestion_of_four_le_card (by decide)
/-- At `ε = 1/2`, the two thickening points and their hull point are simultaneously
instantiated, while the hull point lies outside the thickening. -/
theorem witness_nonvacuity {X : Type*} [Fintype X] [DecidableEq X]
    {a b c d : X} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      TropicalTorus.mk (witnessX (X := X)) ∈ epsBergmanThickening X ε ∧
      TropicalTorus.mk (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε) ∈
        epsBergmanThickening X ε ∧
      TropicalTorus.mk (witnessZ (TaxonPair.mkPair hac) ε) ∈
        tropConvexHull
          ({TropicalTorus.mk (witnessX (X := X)),
            TropicalTorus.mk
              (witnessY (TaxonPair.mkPair hac) (TaxonPair.mkPair hbd) ε)} : Set _) ∧
      TropicalTorus.mk (witnessZ (TaxonPair.mkPair hac) ε) ∉
        epsBergmanThickening X ε := by
  have : Nonempty (TaxonPair X) := ⟨TaxonPair.mkPair hab⟩
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨1 / 2, h0, h1, witnessX_mem_epsBergmanThickening,
    witnessY_mem_epsBergmanThickening hab hac had hbc hbd hcd h0 h1,
    witnessZ_mem_tropConvexHull hab hac had hbc hbd hcd h0, ?_⟩
  exact witnessZ_not_mem_epsBergmanThickening hab hac had hbc hbd hcd h0 h1

end Papers.arxiv_2602_24095

end
