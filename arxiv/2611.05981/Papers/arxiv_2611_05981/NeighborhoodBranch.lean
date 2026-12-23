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

public import Papers.arxiv_2611_05981.NeighborhoodMean

/-!
# Sampling the first signs before all descendant trees
-/

namespace Papers.arxiv_2611_05981.Neighborhood

public section

noncomputable section

open Real Finset SoftField TreeFlow Augmentation LocalRepair

variable {d r : ℕ} {S : Finset (Shape d)} {μ : ℝ}

/-- Recover an ordered tree from one row of signs and an independent
tuple of descendant trees, in row-major order. -/
@[expose] def grow (s : Cloud ↥S) (x : Fin (s.1 * d) → Tree S r) : Plain S r :=
  ⟨s.1, fun j ↦ (fun i ↦ x (finProdFinEquiv (j, i)), s.2 j)⟩

/-- Reindex tree samples by the first sign list and the flattened tuple of subtrees. -/
@[expose] def growEquiv (S : Finset (Shape d)) (r : ℕ) :
    (Σ s : Cloud ↥S, Fin (s.1 * d) → Tree S r) ≃ Plain S r where
  toFun z := grow z.1 z.2
  invFun w := ⟨⟨w.1, fun i ↦ (w.2 i).2⟩, fun j ↦
    ((w.2 (finProdFinEquiv.symm j).1).1 (finProdFinEquiv.symm j).2)⟩
  left_inv := by
    rintro ⟨⟨j, s⟩, x⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext i
    exact congrArg x (finProdFinEquiv.apply_symm_apply i)
  right_inv := by
    rintro ⟨j, x⟩
    simp [grow]

theorem grow_mass (hu : 0 ≤ μ) (s : Cloud ↥S) (x : Fin (s.1 * d) → Tree S r) :
    mass S μ (r + 1) (grow s x) =
      weight (fun _ : ↥S ↦ μ) s * iid (mass S μ r) (s.1 * d) x := by
  rw [mass, weight, weight, (row_sum (mass_sum S hu r) S μ).tsum_eq]
  have h : (∑' _ : ↥S, μ) = S.card * μ := by simp
  rw [h, iid, ← finProdFinEquiv.prod_comp (fun a ↦ mass S μ r (x a)),
    Fintype.prod_prod_type]
  simp only [grow, row, prod_mul_distrib, mul_assoc, mul_comm]
  rfl

/-- Disintegration remains valid for rate zero and rows of length zero. -/
theorem grow_avg (hu : 0 ≤ μ) {f : Tree S (r + 1) → ℝ} (hf : Pay f) :
    avg (mass S μ (r + 1)) f =
      avg (weight (fun _ : ↥S ↦ μ)) fun s ↦
        avg (iid (mass S μ r) (s.1 * d)) fun x ↦ f (grow s x) :=
  (tree_prob S hu (r + 1)).split (s := fun s : Cloud ↥S ↦ iid (mass S μ r) (s.1 * d))
    (growEquiv S r) (grow_mass hu) hf

end

end

end Papers.arxiv_2611_05981.Neighborhood
