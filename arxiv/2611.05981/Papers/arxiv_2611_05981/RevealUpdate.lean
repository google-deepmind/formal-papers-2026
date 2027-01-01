module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.RevealRules
public import Papers.arxiv_2611_05981.RevealCoins
public import Papers.arxiv_2611_05981.ForestBall

/-!
# Reversibility, boundary agreement and shortest paths for Algorithm 1
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset

variable {n m k L : ℕ} {F : Formula n m} {I : Finset (Fin m)}
  {x y : Assignment n} {o : Fin n} {θ : ℝ}

/-- Average the final conditional uniform resampling over the retention
coins. The depth parameter of Algorithm 1 is L+1. -/
@[expose] def update (F : Formula n m) (I : Finset (Fin m)) (o : Fin n)
    (k L : ℕ) (θ : ℝ) (x y : Assignment n) : ℝ :=
  ∑ b, coinMass (layer F I o 1) θ b *
    heat F I (initial F I o L b) (rules F I o k L) x y

theorem update_nonneg (hp : θ ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ update F I o k L θ x y :=
  sum_nonneg fun _ _ ↦ mul_nonneg (coinMass_nonneg _ hp _) heat_nonneg

/-- Each fixed coin draw is already reversible. -/
theorem update_symm : update F I o k L θ x y = update F I o k L θ y x := by
  unfold update
  exact sum_congr rfl fun _ _ ↦ congrArg _ heat_symm

theorem sum_update (hp : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∑ y, update F I o k L θ x y = if Satisfies F I x then 1 else 0 := by
  unfold update
  rw [sum_comm]
  simp only [← mul_sum, sum_heat, ← sum_mul, sum_coinMass _ hp, one_mul]

/-- Positive transitions join solutions that agree at the boundary and
everywhere outside the ball, even before imposing acyclicity. -/
theorem update_support (h : 0 < update F I o k L θ x y) :
    Satisfies F I x ∧ Satisfies F I y ∧
      ∀ i, x i ≠ y i → i ∈ variableBall (coVariables F I) L o := by
  have hex : ∃ b, Satisfies F I x ∧
      y ∈ cell F I (initial F I o L b) (rules F I o k L) x := by
    by_contra! hn
    apply h.ne'
    refine sum_eq_zero fun b _ ↦ ?_
    rw [heat, ite_eq_right (fun he ↦ hn b he.1 he.2), mul_zero]
  obtain ⟨b, hx, hh⟩ := hex
  obtain ⟨hy, he⟩ := mem_cell.mp hh
  refine ⟨hx, hy, fun i hi ↦ ?_⟩
  by_contra hm
  exact hi (he i (subset_run _ _ _ (mem_union_left _ (mem_compl.mpr hm))))

/-- Theorem 4.8(i) on a ball of depth L+1. The shortest path is legal
in the ambient subformula. All its flips are strictly inside the ball. -/
theorem local_update (hp : θ ∈ Set.Icc (0 : ℝ) 1) (hx : Satisfies F I x)
    (ha : (restrictedFactorGraph F (factorBall F I (L + 1) o).2
      (factorBall F I (L + 1) o).1).leviGraph.IsAcyclic) (k : ℕ) :
    (∑ y, update F I o k L θ x y) = 1 ∧
    ∀ y, 0 ≤ update F I o k L θ x y ∧
      update F I o k L θ x y = update F I o k L θ y x ∧
      (0 < update F I o k L θ x y →
        Satisfies F I y ∧ Disjoint (delta x y) (layer F I o (L + 1)) ∧
        ∃ w, SatisfyingPath F I x y w ∧ w.length = hammingDist x y ∧
          ∀ i ∈ w, i ∈ variableBall (coVariables F I) L o) := by
  refine ⟨(sum_update hp).trans (ite_eq_left hx), fun y ↦
    ⟨update_nonneg hp, update_symm, fun h ↦ ?_⟩⟩
  obtain ⟨_, hy, hu⟩ := update_support h
  obtain ⟨w, hw, hl, hs⟩ := forest_ball_route ha hx hy hu
  refine ⟨hy, ?_, w, hw, hl, fun i hi ↦ hu i (hs i hi)⟩
  rw [layer]
  exact disjoint_left.mpr fun i hi hj ↦ (mem_sdiff.mp hj).2 (hu i (mem_delta.mp hi))

end

end

end Papers.arxiv_2611_05981.Reveal
