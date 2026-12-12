module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2607_10119.PathStatistic
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Linarith

/-!
# Evolution of an edge color pair

Conditional on the selected pair of colors, the WSK edge statistic averages the original
pair and the pair obtained by globally exchanging the selected colors.
-/

namespace Papers.arxiv_2607_10119

public section

open SimpleGraph Cslib.Probability.PMF
open scoped BigOperators

variable {V C : Type*} {G : SimpleGraph V} [DecidableEq C]

private def complementChoices (K : Type*) : (K → Bool) ≃ (K → Bool) where
  toFun η x := !η x
  invFun η x := !η x
  left_inv η := by funext x; simp
  right_inv η := by funext x; simp

private theorem edgeScore_add_complement (σ : G.Coloring C) (a b : C) {v w : V}
    (hvw : G.Adj v w) (f : WSKColorPair C → ℝ) (ξ : KempeComponent σ a b → Bool) :
    f (edgeColorPair (kempeSwap σ a b ξ) hvw) +
      f (edgeColorPair (kempeSwap σ a b (fun j ↦ !ξ j)) hvw) =
      f (edgeColorPair σ hvw) + f (edgeColorPair (G.recolorOfEquiv (Equiv.swap a b) σ) hvw) := by
  let H := G.induce (kempeVertices σ a b)
  have hcomp (hv : v ∈ kempeVertices σ a b) (hw : w ∈ kempeVertices σ a b) :
      H.connectedComponentMk ⟨v, hv⟩ = H.connectedComponentMk ⟨w, hw⟩ :=
    ConnectedComponent.sound (show H.Adj ⟨v, hv⟩ ⟨w, hw⟩ from hvw).reachable
  obtain ⟨k, hvk, hwk⟩ : ∃ k : Bool,
      (∀ hv : v ∈ kempeVertices σ a b, ξ (H.connectedComponentMk ⟨v, hv⟩) = k) ∧
      (∀ hw : w ∈ kempeVertices σ a b, ξ (H.connectedComponentMk ⟨w, hw⟩) = k) := by
    by_cases hv : v ∈ kempeVertices σ a b
    · exact ⟨ξ (H.connectedComponentMk ⟨v, hv⟩), fun _ ↦ rfl, fun hw ↦ by rw [hcomp hv hw]⟩
    · by_cases hw : w ∈ kempeVertices σ a b
      · exact ⟨ξ (H.connectedComponentMk ⟨w, hw⟩), fun h ↦ (hv h).elim, fun _ ↦ rfl⟩
      · exact ⟨false, fun h ↦ (hv h).elim, fun h ↦ (hw h).elim⟩
  have hpoint (η : KempeComponent σ a b → Bool) (bit : Bool) (x : V)
      (hx : ∀ h : x ∈ kempeVertices σ a b, η (H.connectedComponentMk ⟨x, h⟩) = bit) :
      kempeSwap σ a b η x = if bit then (Equiv.swap a b) (σ x) else σ x := by
    by_cases h : x ∈ kempeVertices σ a b
    · rw [kempeSwap_apply σ a b η x h]
      rw [show η ((G.induce (kempeVertices σ a b)).connectedComponentMk ⟨x, h⟩) =
        bit from hx h]
    · rw [kempeSwap_apply_of_notMem σ a b η x h]
      have hswap := Equiv.swap_apply_of_ne_of_ne
        (a := a) (b := b) (x := σ x)
        (fun ha ↦ h (mem_kempeVertices_iff.mpr (Or.inl ha)))
        (fun hb ↦ h (mem_kempeVertices_iff.mpr (Or.inr hb)))
      rw [hswap, ite_self]
  have hpair (η : KempeComponent σ a b → Bool) (bit : Bool)
      (hv : ∀ h : v ∈ kempeVertices σ a b, η (H.connectedComponentMk ⟨v, h⟩) = bit)
      (hw : ∀ h : w ∈ kempeVertices σ a b, η (H.connectedComponentMk ⟨w, h⟩) = bit) :
      edgeColorPair (kempeSwap σ a b η) hvw =
        if bit then edgeColorPair (G.recolorOfEquiv (Equiv.swap a b) σ) hvw
        else edgeColorPair σ hvw := by
    cases bit <;> apply Subtype.ext <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, edgeColorPair_val,
        hpoint η _ v hv, hpoint η _ w hw]
    rfl
  rw [hpair ξ k hvk hwk, hpair (fun j ↦ !ξ j) (!k)
    (fun hv ↦ by rw [hvk hv]) (fun hw ↦ by rw [hwk hw])]
  cases k <;> simp [add_comm]

variable [Fintype V] [Fintype C]

/-- The conditional one-step mean of any score of the colors on a fixed edge. -/
theorem expectation_wskColorPairKernel_edgeColorPair
    (σ : G.Coloring C) (a b : C) (hab : a ≠ b) {v w : V} (hvw : G.Adj v w)
    (f : WSKColorPair C → ℝ) :
    expectation (wskColorPairKernel σ ⟨{a, b}, Finset.card_pair hab⟩)
        (fun τ ↦ f (edgeColorPair τ hvw)) =
      (f (edgeColorPair σ hvw) +
        f (edgeColorPair (G.recolorOfEquiv (Equiv.swap a b) σ) hvw)) / 2 := by
  classical
  let K := KempeComponent σ a b
  let : Fintype K := Fintype.ofFinite _
  let μ := uniformOfFintype (K → Bool)
  let g (ξ : K → Bool) := f (edgeColorPair (kempeSwap σ a b ξ) hvw)
  let e := complementChoices K
  have hμ : expectation μ g = expectation μ (fun ξ ↦ g (e ξ)) := by
    have he := expectation_map_equiv μ e g
    change expectation ((uniformOfFintype (K → Bool)).map e) g = _ at he
    rwa [uniformOfFintype_map_equiv] at he
  have hξ (ξ : K → Bool) : g ξ + g (e ξ) =
      f (edgeColorPair σ hvw) + f (edgeColorPair (G.recolorOfEquiv (Equiv.swap a b) σ) hvw) :=
    edgeScore_add_complement σ a b hvw f ξ
  have hsum : expectation μ g + expectation μ (fun ξ ↦ g (e ξ)) =
      f (edgeColorPair σ hvw) +
        f (edgeColorPair (G.recolorOfEquiv (Equiv.swap a b) σ) hvw) := by
    simp only [expectation, ← Finset.sum_add_distrib, ← mul_add, hξ,
      ← Finset.sum_mul, sum_pmf_toReal, one_mul]
  rw [wskColorPairKernel_eq_kempeFlipKernel σ a b hab, kempeFlipKernel, pi_uniformOfFintype,
    expectation, sum_map_mul]
  change expectation μ g = _
  linarith

end

end Papers.arxiv_2607_10119
