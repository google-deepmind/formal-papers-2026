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

public import Papers.arxiv_2611_05981.BallLimitForest

/-!
# One and two independent marked trees
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw Augmentation Filter
open scoped Topology

variable {A : Type} {d r : ℕ} {α C : ℝ}

theorem many_scale {μ : Draw A}
    (h : ∀ (c : ℝ) (f : A → ℝ), μ (fun a ↦ c * f a) = c * μ f)
    (n : ℕ) (c : ℝ) (f : List A → ℝ) :
    many μ n (fun t ↦ c * f t) = c * many μ n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [many, many, ← h]
    exact congrArg μ (funext fun t ↦ ih (fun ts ↦ f (t :: ts)))

theorem tree_scale (P : Policy d) (D : ℝ) (r : ℕ) (c : ℝ) (f : Tree d → ℝ) :
    tree P D r (fun t ↦ c * f t) = c * tree P D r f := by
  induction r generalizing c f with
  | zero => rw [tree, tree, E_mul]
  | succ r ih =>
    rw [tree, tree]
    simp only [mixDegree, BallLimit.labels, many_scale ih, E_mul,
      mul_left_comm (pois _ _) c, tsum_mul_left]

/-- A fallback on lists shorter than the stipulated length. -/
@[expose] def firstTree (ts : List (Tree d)) := ts.headD (.node false [] [])

/-- A scalar test at the root. -/
@[expose] def single (g : Tree d → ℝ) (ts : List (Tree d)) := g (firstTree ts)

/-- Test of a pair of trees. -/
@[expose] def both (g : Tree d → Tree d → ℝ) (ts : List (Tree d)) :=
  g (firstTree ts) (firstTree ts.tail)

theorem single_eq (P : Policy d) (D : ℝ) (r : ℕ) (g : Tree d → ℝ) :
    forest P D [r] (single g) = tree P D r g := by simp [forest, single, firstTree]

theorem both_eq (P : Policy d) (D : ℝ) (r : ℕ) (g : Tree d → Tree d → ℝ) :
    forest P D [r, r] (both g) = tree P D r fun t ↦ tree P D r (g t) := by
  simp [forest, both, firstTree]

theorem both_product (P : Policy d) (D : ℝ) (r : ℕ) (g : Tree d → ℝ) :
    forest P D [r, r] (both (fun a b ↦ g a * g b)) = tree P D r g * tree P D r g := by
  rw [both_eq]
  simp only [tree_scale, mul_comm _ (tree P D r g)]

theorem two_roots (P : Policy d) (hα : 0 ≤ α) (hC : 0 ≤ C)
    (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in density α, ∀ (v w : Vertex d i)
      (f : Graph d i → Assignment (size d i.1) → ℝ) (g : Tree d → Tree d → ℝ),
      v ≠ w → Uniform C f → (∀ t, Bdd C (g t)) → Compatible [r, r] [v, w] [] f (both g) →
      |finite P i f - tree P (rate d α) r (fun t ↦ tree P (rate d α) r (g t))| < ε := by
  filter_upwards [forest_limit P hα hC [r, r] hε] with i hi
  intro v w f g hv hf hg he
  rw [← both_eq]
  exact hi [v, w] _ _ rfl (by simp [hv]) hf (fun _ ↦ hg _ _) he

end

end

end Papers.arxiv_2611_05981.BallLimit
