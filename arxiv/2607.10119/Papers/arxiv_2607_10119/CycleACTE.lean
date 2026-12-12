module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Papers.arxiv_2607_10119.CycleReveal
public import Papers.arxiv_2607_10119.CycleComparisonPinned
public import Papers.arxiv_2607_10119.Tensorization
import Papers.arxiv_2607_10119.ChordalFiber
import Papers.arxiv_2607_10119.ChordalRevealEntropy
import Papers.arxiv_2607_10119.CycleACTEIteration
import Mathlib.Tactic

/-!
# Approximate colorwise tensorization for a pinned cycle

An empty reveal leaves a pinned cycle on a smaller palette. A nonempty reveal
leaves a chordal graph with a surviving pinned clique.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators ENNReal
open Cslib.Probability.PMF
open SimpleGraph

universe u

variable {n : ℕ}

private theorem cyclePinned_revealUniv_eq {C : Type u} [Fintype C] [DecidableEq C] {ξ ζ : C}
    (x y : PinnedCycleColoring n ξ ζ) :
    revealEdgeOutside Finset.univ x = revealEdgeOutside Finset.univ y := by
  funext v
  simp [revealEdgeOutside, revealOutside]

private theorem acte_two_color_pinnedCycle {C : Type u} [Fintype C] [DecidableEq C] {ξ ζ : C}
    [Nonempty (PinnedCycleColoring n ξ ζ)] (hcard : Fintype.card C = 2)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ACTE (uniformOfFintype (PinnedCycleColoring n ξ ζ)) (fun x v ↦ x.val v) (1 / δ) := by
  classical
  refine ⟨one_div_pos.mpr hδ, fun f hf ↦ ?_⟩
  let μ := uniformOfFintype (PinnedCycleColoring n ξ ζ)
  let S : Finset C := Finset.univ
  have htwo : 2 = S.card := hcard.symm.trans (Finset.card_univ).symm
  have hps : S.powersetCard 2 = {S} := by rw [htwo, Finset.powersetCard_self]
  change entropy μ f ≤ (1 / δ) * ∑ T ∈ S.powersetCard 2,
    expectedConditionalEntropy μ (revealEdgeOutside T) f
  rw [hps, Finset.sum_singleton, expectedConditionalEntropy_of_constant μ _
    cyclePinned_revealUniv_eq f]
  have hle : 1 ≤ 1 / δ := (one_le_div hδ).mpr hδ'
  exact le_of_eq_of_le (one_mul _).symm (mul_le_mul_of_nonneg_right hle (entropy_nonneg μ hf))

open Classical in
/-- The refined first-reveal inequality with the two branches expressed as
one weighted conditional-entropy sum. -/
@[expose] def RefinedCycleFirstReveal (n : ℕ) (δ : ℝ) : Prop :=
  ∀ {C : Type u} [Fintype C] [DecidableEq C] (ξ ζ : C)
    [Nonempty (PinnedCycleColoring n ξ ζ)], ξ ≠ ζ → 3 ≤ Fintype.card C →
    ∀ f : PinnedCycleColoring n ξ ζ → ℝ, (∀ x, 0 ≤ f x) →
      let μ := uniformOfFintype (PinnedCycleColoring n ξ ζ)
      ((Fintype.card C : ℝ) - 2) * δ * entropy μ f ≤
        ∑ c : C, expectation μ (fun σ ↦
          (if σ.val.colorClass c = ∅ then δ else 1) *
            conditionalEntropy μ (revealEdgeOutside (eraseColorPalette c)) f σ)

private theorem edgePinned_reveal_chordal_bound {V C : Type*} [Fintype V] [Fintype C]
    [DecidableEq C] {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) {ξ ζ : C}
    (hne : ξ ≠ ζ) [Nonempty (EdgePinnedColoring G u v ξ ζ)]
    (S : Finset C) (hq : 2 ≤ Fintype.card S) (x : EdgePinnedColoring G u v ξ ζ)
    (hChord : (G.induce (unpinnedVertices S x.val)).IsChordal)
    (f : EdgePinnedColoring G u v ξ ζ → ℝ) (hf : ∀ y, 0 ≤ f y) :
    let μ := uniformOfFintype (EdgePinnedColoring G u v ξ ζ)
    conditionalEntropy μ (revealEdgeOutside S) f x ≤
      ∑ T ∈ S.powersetCard 2, conditionalExpectation μ (revealEdgeOutside S)
        (conditionalEntropy μ (revealEdgeOutside T) f) x := by
  classical
  let Ω := EdgePinnedColoring G u v ξ ζ
  let μ := uniformOfFintype Ω
  let a := edgePinnedColoringEquiv (G := G) u v hadj.ne ξ ζ hne
  let e := edgePinnedRevealEquiv hadj.ne hne S x
  let U := unpinnedVertices S (a x).val
  let J := revealPinSet {u, v} S (a x).val
  let γ := revealPinColoring {u, v} S (a x).val
  let Y := PinnedColoring J γ
  let : Nonempty Y := ⟨e ⟨x, rfl⟩⟩
  have hChord' : (G.induce U).IsChordal := by
    change (G.induce (unpinnedVertices S
      (edgePinnedColoringEquiv u v hadj.ne ξ ζ hne x).val)).IsChordal
    rw [edgePinnedColoringEquiv_val]
    exact hChord
  have hK : G.IsClique ({u, v} : Set V) := isClique_pair.mpr (fun _ ↦ hadj)
  have hJ : (G.induce U).IsClique J := isClique_revealPinSet hK S (a x).val
  have hA : ACTE (uniformOfFintype Y) (fun (σ : Y) (w : U) ↦ σ.val w) 1 :=
    acte_pinned_chordal_with_fintype (κ := γ) hChord' hJ hq inferInstance
  have href : ∀ {S' T' : Finset C}, T' ⊆ S' → ∀ {y z : Ω},
      revealEdgeOutside T' y = revealEdgeOutside T' z →
        revealEdgeOutside S' y = revealEdgeOutside S' z :=
    fun {_ _} hsub {_ _} h ↦ revealOutside_refines hsub h
  have hb := uniformFiber_revealPairs_le_of_acte (fun T ↦ revealEdgeOutside T) href S x f hf e
    (fun σ w ↦ σ.val w) (fun P y z ↦ edgePinnedReveal_lifted_eq_iff hadj.ne hne S x P y z) hA
  simpa only [one_mul] using hb

private theorem acte_pinnedCycle_aux (q : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hRef : RefinedCycleFirstReveal.{u} n δ) :
    ∀ {C : Type u} [Fintype C] [DecidableEq C] (ξ ζ : C)
      [Nonempty (PinnedCycleColoring n ξ ζ)], ξ ≠ ζ → Fintype.card C = q → 2 ≤ q →
      ACTE (uniformOfFintype (PinnedCycleColoring n ξ ζ)) (fun x v ↦ x.val v) (1 / δ) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro C _ _ ξ ζ _ hξζ hq h2
    classical
    by_cases hq2 : q = 2
    · exact acte_two_color_pinnedCycle (hq.trans hq2) hδ hδ'
    · let Ω := PinnedCycleColoring n ξ ζ
      let μ := uniformOfFintype Ω
      let S : Finset C := Finset.univ
      let r (T : Finset C) (x : Ω) := revealEdgeOutside T x
      let w (c : C) (x : Ω) := if x.val.colorClass c = ∅ then δ else 1
      have h3 : 3 ≤ Fintype.card C := by omega
      have hS : 3 ≤ S.card := by simpa only [S, Finset.card_univ] using h3
      refine ⟨one_div_pos.mpr hδ, fun f hf ↦ ?_⟩
      have hlocal (c : C) (_ : c ∈ S) (x : Ω) :
          w c x * conditionalEntropy μ (r (S.erase c)) f x ≤
            ∑ T ∈ (S.erase c).powersetCard 2,
              conditionalExpectation μ (r (S.erase c)) (conditionalEntropy μ (r T) f) x := by
        let T₀ := eraseColorPalette c
        have hT : Fintype.card T₀ = q - 1 := by
          simp [T₀, eraseColorPalette, hq]
        have hT2 : 2 ≤ Fintype.card T₀ := by omega
        have hTlt : Fintype.card T₀ < q := by omega
        have href : ∀ {S' T' : Finset C}, T' ⊆ S' → ∀ {y z : Ω}, r T' y = r T' z →
            r S' y = r S' z := fun {_ _} hsub {_ _} h ↦ revealOutside_refines hsub h
        change w c x * conditionalEntropy μ (r T₀) f x ≤ _
        by_cases hE : x.val.colorClass c = ∅
        · have hξ : ξ ∈ T₀ := by
            have h := color_ne_of_empty_class x.val c hE 0
            rw [x.property.1] at h
            exact Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩
          have hζ : ζ ∈ T₀ := by
            have h := color_ne_of_empty_class x.val c hE (Fin.last (n + 2))
            rw [x.property.2] at h
            exact Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩
          let e := emptyEdgeRevealEquiv c x hE hξ hζ
          let ξ' : T₀ := ⟨ξ, hξ⟩
          let ζ' : T₀ := ⟨ζ, hζ⟩
          let : Nonempty (PinnedCycleColoring n ξ' ζ') := ⟨e ⟨x, rfl⟩⟩
          have hne' : ξ' ≠ ζ' := fun h ↦ hξζ (congrArg Subtype.val h)
          have hA := ih _ hTlt ξ' ζ' hne' rfl hT2
          have hb := uniformFiber_revealPairs_le_of_acte r href T₀ x f hf e
            (fun σ v ↦ σ.val v)
            (fun P y z ↦ emptyEdgeReveal_lifted_eq_iff c x hE hξ hζ P y z) hA
          change conditionalEntropy μ (r T₀) f x ≤
            (1 / δ) * ∑ P ∈ T₀.powersetCard 2, conditionalExpectation μ (r T₀)
              (conditionalEntropy μ (r P) f) x at hb
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ] at hb
          simpa only [w, hE, ite_true, mul_comm δ] using hb
        · let U := unpinnedVertices T₀ x.val
          have hU : U ≠ Set.univ := by
            intro he
            obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hE
            have hmem : z ∈ U := he.symm ▸ Set.mem_univ z
            exact (Finset.mem_erase.mp hmem).1 hz
          have hChord : ((cycleGraph (n + 3)).induce U).IsChordal :=
            cycle_induce_isChordal_of_proper (by omega) hU
          have hb := edgePinned_reveal_chordal_bound cycle_pinned_edge_adj hξζ T₀ hT2 x hChord f hf
          simpa only [w, hE, ite_false, one_mul] using hb
      have hfirst := hRef ξ ζ hξζ h3 f hf
      have hconstant : expectedConditionalEntropy μ (r S) f = entropy μ f :=
        expectedConditionalEntropy_of_constant μ (r S) cyclePinned_revealUniv_eq f
      have hfirst' : ((S.card : ℝ) - 2) * δ * expectedConditionalEntropy μ (r S) f ≤
          ∑ c ∈ S, expectation μ (fun x ↦ w c x * conditionalEntropy μ (r (S.erase c)) f x) := by
        simpa only [S, Finset.card_univ, hconstant] using hfirst
      have hBound := remainingPairs_of_weighted_first_reveal μ r S hS f δ w hfirst' hlocal
      change entropy μ f ≤ (1 / δ) * ∑ P ∈ S.powersetCard 2, expectedConditionalEntropy μ (r P) f
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]
      simpa only [hconstant, mul_comm δ] using hBound

/-- Lemma 4.11 from its refined one-color inequality. -/
theorem acte_pinnedCycle_of_refined {C : Type u} [Fintype C] [DecidableEq C] (ξ ζ : C)
    [Nonempty (PinnedCycleColoring n ξ ζ)] (hξζ : ξ ≠ ζ) (hq : 2 ≤ Fintype.card C)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hRef : RefinedCycleFirstReveal.{u} n δ) :
    ACTE (uniformOfFintype (PinnedCycleColoring n ξ ζ)) (fun x v ↦ x.val v) (1 / δ) :=
  acte_pinnedCycle_aux (Fintype.card C) hδ hδ' hRef ξ ζ hξζ rfl hq

end

end Papers.arxiv_2607_10119
