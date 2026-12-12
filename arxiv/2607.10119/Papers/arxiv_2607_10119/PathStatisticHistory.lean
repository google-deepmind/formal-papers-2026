module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2607_10119.PathStatistic
import Papers.arxiv_2607_10119.PathStatisticStep
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Papers.arxiv_2607_10119.ConcentrationArithmetic

/-!
# A path edge statistic after a fixed color-pair history

The conditional WSK law along a fixed schedule of color pairs has dyadic expectations
for integer-valued scores of an edge color pair.
-/

namespace Papers.arxiv_2607_10119

public section

open SimpleGraph Cslib.Probability.PMF
open scoped BigOperators

variable {V C : Type*} {G : SimpleGraph V} [DecidableEq C] [Fintype V] [Fintype C]

/-- Relabel an unordered pair by exchanging two colors. -/
@[expose] def swapColorPair (a b : C) (S : WSKColorPair C) : WSKColorPair C :=
  ⟨S.val.map (Equiv.swap a b).toEmbedding, by simp [S.property]⟩

/-- WSK evolution conditional on the given schedule, starting at a specified coloring. -/
@[expose]
noncomputable def wskColorPairHistory (σ : G.Coloring C) (history : List (WSKColorPair C)) :
    PMF (G.Coloring C) :=
  history.foldl (fun μ S ↦ μ.bind (fun τ ↦ wskColorPairKernel τ S)) (PMF.pure σ)

private theorem expectation_wskColorPairHistory_snoc (σ : G.Coloring C)
    (history : List (WSKColorPair C)) (a b : C) (hab : a ≠ b)
    {v w : V} (hvw : G.Adj v w) (f : WSKColorPair C → ℝ) :
    expectation (wskColorPairHistory σ (history ++ [⟨{a, b}, Finset.card_pair hab⟩]))
        (fun τ ↦ f (edgeColorPair τ hvw)) =
      (expectation (wskColorPairHistory σ history) (fun τ ↦ f (edgeColorPair τ hvw)) +
        expectation (wskColorPairHistory σ history)
          (fun τ ↦ f (swapColorPair a b (edgeColorPair τ hvw)))) / 2 := by
  have hswap (τ : G.Coloring C) :
      edgeColorPair (G.recolorOfEquiv (Equiv.swap a b) τ) hvw =
        swapColorPair a b (edgeColorPair τ hvw) := by
    apply Subtype.ext
    change ({(Equiv.swap a b) (τ v), (Equiv.swap a b) (τ w)} : Finset C) =
      ({τ v, τ w} : Finset C).map (Equiv.swap a b).toEmbedding
    simp
  simp only [wskColorPairHistory, List.foldl_append, List.foldl_cons, List.foldl_nil]
  let μ := wskColorPairHistory σ history
  let κ (τ : G.Coloring C) := wskColorPairKernel τ ⟨{a, b}, Finset.card_pair hab⟩
  change expectation (μ.bind κ) (fun τ ↦ f (edgeColorPair τ hvw)) = _
  have hmap : expectation (μ.bind κ) (fun τ ↦ f (edgeColorPair τ hvw)) =
      expectation μ (fun τ ↦ expectation (κ τ) (fun ρ ↦ f (edgeColorPair ρ hvw))) :=
    sum_bind_mul μ κ _
  rw [hmap]
  calc
    _ = expectation μ (fun τ ↦ (f (edgeColorPair τ hvw) +
        f (swapColorPair a b (edgeColorPair τ hvw))) / 2) := by
      congr 1
      funext τ
      exact (expectation_wskColorPairKernel_edgeColorPair τ a b hab hvw f).trans
        (by rw [hswap])
    _ = _ := by
      simp only [expectation, ← mul_div_assoc, ← Finset.sum_div, mul_add,
        Finset.sum_add_distrib, μ, wskColorPairHistory]

/-- For a fixed WSK color-pair history, multiplying the expected integer score at
an edge by two to the power of the history length gives an integer. -/
theorem wskColorPairHistory_edgeScore_dyadic (σ : G.Coloring C) {v w : V}
    (hvw : G.Adj v w) (history : List (WSKColorPair C)) (f : WSKColorPair C → ℤ) :
    ∃ z : ℤ, (2 : ℝ) ^ history.length *
      expectation (wskColorPairHistory σ history) (fun τ ↦ (f (edgeColorPair τ hvw) : ℝ)) = z := by
  classical
  induction history using List.reverseRecOn generalizing f with
  | nil =>
    refine ⟨f (edgeColorPair σ hvw), ?_⟩
    simp [wskColorPairHistory, expectation, PMF.pure_apply, apply_ite ENNReal.toReal, ite_mul]
  | append_singleton history S ih =>
    obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp S.property
    have h : S = (⟨{a, b}, Finset.card_pair hab⟩ : WSKColorPair C) := Subtype.ext hS
    subst S
    obtain ⟨z₁, hz₁⟩ := ih f
    obtain ⟨z₂, hz₂⟩ := ih (fun T ↦ f (swapColorPair a b T))
    refine ⟨z₁ + z₂, ?_⟩
    rw [expectation_wskColorPairHistory_snoc σ history a b hab hvw (fun T ↦ (f T : ℝ))]
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add, pow_succ,
      Int.cast_add]
    linarith

/-- Edges with identical initial pairs retain identical mean scores given a fixed history. -/
theorem expectation_wskColorPairHistory_eq_of_same_edgePair (σ : G.Coloring C)
    {v w x y : V} (hvw : G.Adj v w) (hxy : G.Adj x y)
    (hsame : edgeColorPair σ hvw = edgeColorPair σ hxy)
    (history : List (WSKColorPair C)) (f : WSKColorPair C → ℝ) :
    expectation (wskColorPairHistory σ history) (fun τ ↦ f (edgeColorPair τ hvw)) =
      expectation (wskColorPairHistory σ history) (fun τ ↦ f (edgeColorPair τ hxy)) := by
  classical
  induction history using List.reverseRecOn generalizing f with
  | nil =>
    simp [wskColorPairHistory, expectation, PMF.pure_apply, apply_ite ENNReal.toReal,
      ite_mul, hsame]
  | append_singleton history S ih =>
    obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp S.property
    have h : S = (⟨{a, b}, Finset.card_pair hab⟩ : WSKColorPair C) := Subtype.ext hS
    subst S
    rw [expectation_wskColorPairHistory_snoc σ history a b hab hvw f,
      expectation_wskColorPairHistory_snoc σ history a b hab hxy f, ih f,
      ih (fun T ↦ f (swapColorPair a b T))]

/-- Starting at the alternating coloring, the normalized edge frequency stays on the
dyadic grid in expectation because all edges have the same conditional mean. -/
theorem wskColorPairHistory_pathFrequency_dyadic {n : ℕ} (a b : C) (hab : a ≠ b)
    (history : List (WSKColorPair C)) (S : WSKColorPair C) :
    ∃ k : ℤ, (2 : ℝ) ^ history.length *
      expectation (wskColorPairHistory (pathAlternatingColoring n a b hab) history)
        (pathEdgeColorFrequency S) = k := by
  let σ := pathAlternatingColoring n a b hab
  let μ := wskColorPairHistory σ history
  let i₀ : Fin (n + 1) := ⟨0, Nat.zero_lt_succ _⟩
  let edge (i : Fin (n + 1)) : (pathGraph (n + 2)).Adj i.castSucc i.succ :=
    pathGraph_adj.mpr (Or.inl rfl)
  let z (i : Fin (n + 1)) (τ : (pathGraph (n + 2)).Coloring C) : ℝ :=
    if edgeColorPair τ (edge i) = S then 1 else 0
  have hsame (i : Fin (n + 1)) : expectation μ (z i) = expectation μ (z i₀) :=
    expectation_wskColorPairHistory_eq_of_same_edgePair σ (edge i) (edge i₀)
      (by simp only [σ, edgeColorPair_pathAlternatingColoring]) history
      (fun T ↦ if T = S then 1 else 0)
  have hmean : expectation μ (pathEdgeColorFrequency S) = expectation μ (z i₀) := calc
    _ = (∑ i : Fin (n + 1), expectation μ (z i)) / (n + 1) := by
      simp only [pathEdgeColorFrequency, expectation, ← mul_div_assoc, ← Finset.sum_div,
        Finset.mul_sum, z]
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [hsame, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      field_simp
  obtain ⟨k, hk⟩ := wskColorPairHistory_edgeScore_dyadic σ (edge i₀) history
    (fun T ↦ if T = S then 1 else 0)
  refine ⟨k, ?_⟩
  change (2 : ℝ) ^ history.length * expectation μ (pathEdgeColorFrequency S) = k
  rw [hmean]
  simpa [z, μ, apply_ite (Int.cast : ℤ → ℝ)] using hk

/-- The normalized edge-frequency mean stays separated from the stationary mean as in (44). -/
theorem wskColorPairHistory_pathFrequency_gap {n : ℕ} (a b : C) (hab : a ≠ b)
    (history : List (WSKColorPair C)) (S : WSKColorPair C) (hq : 3 ≤ Fintype.card C) :
    1 / ((2 : ℝ) ^ history.length * ((Fintype.card C).choose 2 : ℝ)) ≤
      |expectation (wskColorPairHistory (pathAlternatingColoring n a b hab) history)
        (pathEdgeColorFrequency S) - 1 / ((Fintype.card C).choose 2 : ℝ)| :=
  choose_two_dyadic_gap (Fintype.card C) history.length hq _
    (wskColorPairHistory_pathFrequency_dyadic a b hab history S)

end

end Papers.arxiv_2607_10119
