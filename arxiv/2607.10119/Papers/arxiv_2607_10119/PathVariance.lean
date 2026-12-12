module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2607_10119.Concentration
public import Papers.arxiv_2607_10119.PathStatistic
import Papers.arxiv_2607_10119.PathBoundary
import Papers.arxiv_2607_10119.PathVarianceAlgebra
import CslibFrontier.Probability.Product
import Mathlib.Tactic

/-!
# One-step variance of the path edge frequency

Only boundary edges can change their unordered color pair in a fixed WSK update.
Each such edge follows one component bit.
-/

namespace Papers.arxiv_2607_10119

public section

open SimpleGraph Cslib.Probability.PMF
open scoped BigOperators

variable {C : Type*} [DecidableEq C] {n : ℕ}

private theorem edgeColorPair_kempeSwap (σ : (pathGraph (n + 2)).Coloring C)
    (a b : C) (ξ : KempeComponent σ a b → Bool) (i : Fin (n + 1)) :
    edgeColorPair (kempeSwap σ a b ξ) (v := i.castSucc) (w := i.succ)
        (pathGraph_adj.mpr (Or.inl rfl)) =
      if (pathBoundaryComponent σ a b i).elim false ξ then
        edgeColorPair ((pathGraph (n + 2)).recolorOfEquiv (Equiv.swap a b) σ)
          (v := i.castSucc) (w := i.succ) (pathGraph_adj.mpr (Or.inl rfl))
      else edgeColorPair σ (v := i.castSucc) (w := i.succ) (pathGraph_adj.mpr (Or.inl rfl)) := by
  classical
  let G := pathGraph (n + 2)
  let l := i.castSucc
  let r := i.succ
  let S := kempeVertices σ a b
  let H := G.induce S
  let τ := G.recolorOfEquiv (Equiv.swap a b) σ
  let he : G.Adj l r := pathGraph_adj.mpr (Or.inl rfl)
  have hpair (σ₁ σ₂ : G.Coloring C) (hl : σ₁ l = σ₂ l) (hr : σ₁ r = σ₂ r) :
      edgeColorPair σ₁ he = edgeColorPair σ₂ he := by
    apply Subtype.ext
    simp only [edgeColorPair_val, hl, hr]
  have hout (x : Fin (n + 2)) (hx : x ∉ S) : τ x = σ x :=
    Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ hx (mem_kempeVertices_iff.mpr (Or.inl h)))
      (fun h ↦ hx (mem_kempeVertices_iff.mpr (Or.inr h)))
  change edgeColorPair (kempeSwap σ a b ξ) he =
    if (pathBoundaryComponent σ a b i).elim false ξ then edgeColorPair τ he else edgeColorPair σ he
  by_cases hl : l ∈ S
  · by_cases hr : r ∈ S
    · have hlabel : pathBoundaryComponent σ a b i = none := by
        have hl' : i.castSucc ∈ kempeVertices σ a b := hl
        have hr' : i.succ ∈ kempeVertices σ a b := hr
        simp only [pathBoundaryComponent, dite_eq_left hl', ite_eq_left hr']
      have hcomp : H.connectedComponentMk ⟨l, hl⟩ = H.connectedComponentMk ⟨r, hr⟩ :=
        ConnectedComponent.sound (show H.Adj ⟨l, hl⟩ ⟨r, hr⟩ from he).reachable
      have hfixed : edgeColorPair τ he = edgeColorPair σ he := by
        apply Subtype.ext
        simp only [edgeColorPair_val]
        change ({Equiv.swap a b (σ l), Equiv.swap a b (σ r)} : Finset C) = {σ l, σ r}
        have hne := σ.valid he
        rcases mem_kempeVertices_iff.mp hl with hl' | hl' <;>
          rcases mem_kempeVertices_iff.mp hr with hr' | hr' <;>
          simp_all [Finset.pair_comm]
      simp only [hlabel, Option.elim_none, Bool.false_eq_true, ite_false]
      by_cases hx : ξ (H.connectedComponentMk ⟨l, hl⟩)
      · apply (hpair _ τ ?_ ?_).trans hfixed
        · rw [kempeSwap_apply σ a b ξ l hl, ite_eq_left hx]
          rfl
        · rw [kempeSwap_apply σ a b ξ r hr, ite_eq_left (hcomp ▸ hx)]
          rfl
      · apply hpair _ σ
        · rw [kempeSwap_apply σ a b ξ l hl, ite_eq_right hx]
        · rw [kempeSwap_apply σ a b ξ r hr, ite_eq_right (hcomp ▸ hx)]
    · have hlabel : pathBoundaryComponent σ a b i = some (H.connectedComponentMk ⟨l, hl⟩) := by
        have hl' : i.castSucc ∈ kempeVertices σ a b := hl
        have hr' : i.succ ∉ kempeVertices σ a b := hr
        simp only [pathBoundaryComponent, dite_eq_left hl', ite_eq_right hr']
        rfl
      simp only [hlabel, Option.elim_some]
      by_cases hx : ξ (H.connectedComponentMk ⟨l, hl⟩)
      · rw [ite_eq_left hx]
        apply hpair _ τ
        · rw [kempeSwap_apply σ a b ξ l hl, ite_eq_left hx]
          rfl
        · rw [kempeSwap_apply_of_notMem σ a b ξ r hr, hout r hr]
      · rw [ite_eq_right hx]
        apply hpair _ σ
        · rw [kempeSwap_apply σ a b ξ l hl, ite_eq_right hx]
        · exact kempeSwap_apply_of_notMem σ a b ξ r hr
  · by_cases hr : r ∈ S
    · have hlabel : pathBoundaryComponent σ a b i = some (H.connectedComponentMk ⟨r, hr⟩) := by
        have hl' : i.castSucc ∉ kempeVertices σ a b := hl
        have hr' : i.succ ∈ kempeVertices σ a b := hr
        simp only [pathBoundaryComponent, dite_eq_right hl', dite_eq_left hr']
        rfl
      simp only [hlabel, Option.elim_some]
      by_cases hx : ξ (H.connectedComponentMk ⟨r, hr⟩)
      · rw [ite_eq_left hx]
        apply hpair _ τ
        · rw [kempeSwap_apply_of_notMem σ a b ξ l hl, hout l hl]
        · rw [kempeSwap_apply σ a b ξ r hr, ite_eq_left hx]
          rfl
      · rw [ite_eq_right hx]
        apply hpair _ σ
        · exact kempeSwap_apply_of_notMem σ a b ξ l hl
        · rw [kempeSwap_apply σ a b ξ r hr, ite_eq_right hx]
    · have hlabel : pathBoundaryComponent σ a b i = none := by
        have hl' : i.castSucc ∉ kempeVertices σ a b := hl
        have hr' : i.succ ∉ kempeVertices σ a b := hr
        simp only [pathBoundaryComponent, dite_eq_right hl', dite_eq_right hr']
      simp only [hlabel, Option.elim_none, Bool.false_eq_true, ite_false]
      exact hpair _ σ (kempeSwap_apply_of_notMem σ a b ξ l hl)
        (kempeSwap_apply_of_notMem σ a b ξ r hr)

variable [Fintype C]

/-- The one-step variance estimate in the proof of Lemma 5.2. -/
theorem variance_wskColorPairKernel_pathEdgeColorFrequency
    (σ : (pathGraph (n + 2)).Coloring C) (a b : C) (hab : a ≠ b) (T : WSKColorPair C) :
    variance (wskColorPairKernel σ ⟨{a, b}, Finset.card_pair hab⟩)
      (pathEdgeColorFrequency T) ≤ 1 / (n + 1 : ℝ) := by
  classical
  let K := KempeComponent σ a b
  let : Fintype K := Fintype.ofFinite _
  let M : ℝ := n + 1
  let τ := (pathGraph (n + 2)).recolorOfEquiv (Equiv.swap a b) σ
  let z (ρ : (pathGraph (n + 2)).Coloring C) (i : Fin (n + 1)) : ℝ :=
    if edgeColorPair ρ (v := i.castSucc) (w := i.succ) (pathGraph_adj.mpr (Or.inl rfl)) = T then
      1 else 0
  let d (i : Fin (n + 1)) := z τ i - z σ i
  let A (k : K) := ∑ i ∈ componentBoundaryEdges σ a b k, d i
  let D (k : K) := A k / M
  let L (i : Fin (n + 1)) := pathBoundaryComponent σ a b i
  have hscore (ξ : K → Bool) :
      pathEdgeColorFrequency T (kempeSwap σ a b ξ) =
        pathEdgeColorFrequency T σ + ∑ k, if ξ k then D k else 0 := by
    have hpoint (i : Fin (n + 1)) :
        z (kempeSwap σ a b ξ) i = z σ i + (L i).elim 0 (fun k ↦ if ξ k then d i else 0) := by
      by_cases h : (L i).elim false ξ
      · have he := edgeColorPair_kempeSwap σ a b ξ i
        change _ = (if (L i).elim false ξ then _ else _) at he
        rw [ite_eq_left h] at he
        have hz : z (kempeSwap σ a b ξ) i = z τ i := by simp only [z, he, τ]
        cases hL : L i with
        | none => simp [hL] at h
        | some k =>
          simp only [hL, Option.elim_some] at h
          rw [hz, Option.elim_some, ite_eq_left h]
          dsimp [d]
          ring
      · have he := edgeColorPair_kempeSwap σ a b ξ i
        change _ = (if (L i).elim false ξ then _ else _) at he
        rw [ite_eq_right h] at he
        have hz : z (kempeSwap σ a b ξ) i = z σ i := by simp only [z, he]
        cases hL : L i with
        | none => simp [hz]
        | some k =>
          simp only [hL, Option.elim_some] at h
          rw [hz, Option.elim_some, ite_eq_right h, add_zero]
    have hgroup : (∑ k, if ξ k then D k else 0) =
        (∑ i, (L i).elim 0 (fun k ↦ if ξ k then d i else 0)) / M := by
      calc
        _ = (∑ k, ∑ i ∈ componentBoundaryEdges σ a b k, if ξ k then d i else 0) / M := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro k _
          by_cases h : ξ k <;> simp [D, A, h]
        _ = _ := congrArg (· / M) (sum_componentBoundaryEdges σ a b
          (fun k i ↦ if ξ k then d i else 0))
    change (∑ i, z (kempeSwap σ a b ξ) i) / M = (∑ i, z σ i) / M + _
    simp only [hpoint, Finset.sum_add_distrib, add_div, hgroup]
  have hvar : variance (wskColorPairKernel σ ⟨{a, b}, Finset.card_pair hab⟩)
      (pathEdgeColorFrequency T) = (∑ k, D k ^ 2) / 4 := by
    rw [wskColorPairKernel_eq_kempeFlipKernel σ a b hab, kempeFlipKernel, pi_uniformOfFintype,
      variance_map]
    simp only [hscore]
    exact variance_uniform_affine_bit_sum (pathEdgeColorFrequency T σ) D
  have hM : 0 < M := by dsimp [M]; positivity
  have hd (i : Fin (n + 1)) : |d i| ≤ 1 := by
    simp only [d, z]
    split <;> split <;> norm_num
  have hA (k : K) : |A k| ≤ ((componentBoundaryEdges σ a b k).card : ℝ) := by
    calc
      _ ≤ ∑ i ∈ componentBoundaryEdges σ a b k, |d i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ componentBoundaryEdges σ a b k, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hd i
      _ = _ := by simp
  have hsq (k : K) : A k ^ 2 ≤ 2 * ((componentBoundaryEdges σ a b k).card : ℝ) := by
    have hc : ((componentBoundaryEdges σ a b k).card : ℝ) ≤ 2 := by
      exact_mod_cast card_componentBoundaryEdges_le_two σ a b k
    calc
      _ = |A k| ^ 2 := (sq_abs _).symm
      _ ≤ ((componentBoundaryEdges σ a b k).card : ℝ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hA k) 2
      _ ≤ _ := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
  have hsum : ∑ k, A k ^ 2 ≤ 2 * M := by
    calc
      _ ≤ ∑ k, 2 * ((componentBoundaryEdges σ a b k).card : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ hsq k
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        dsimp [M]
        exact_mod_cast sum_card_componentBoundaryEdges_le σ a b
  rw [hvar]
  simp only [D, div_pow, ← Finset.sum_div, div_div]
  change (∑ k, A k ^ 2) / (M ^ 2 * 4) ≤ 1 / M
  apply (div_le_div_iff₀ (by positivity) hM).mpr
  nlinarith [mul_le_mul_of_nonneg_right hsum hM.le, sq_nonneg M]

end

end Papers.arxiv_2607_10119
