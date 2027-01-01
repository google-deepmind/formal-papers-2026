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

public import Papers.arxiv_2611_05981.BallLimitSplit

/-!
# Ordered finite-radius Poisson trees and independent forests
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw Augmentation Filter
open scoped Topology

variable {d : ℕ} {A : Type} {D C : ℝ}

/-- A finite ordered signed tree. The children of the successive clauses are
concatenated in blocks of size `d`. The distances are measured in variable levels.
We store independent fair spins even in models where the observer ignores them. -/
inductive Tree (d : ℕ) where
  /-- Spin, incident patterns and the ordered subtrees below these patterns. -/
  | node (spin : Bool) (marks : List (Signs d)) (children : List (Tree d))

/-- An expectation operator on real tests. -/
abbrev Draw (X : Type) := (X → ℝ) → ℝ

/-- Uniform norm bound on a test. -/
@[expose] def Bdd (C : ℝ) (f : A → ℝ) := ∀ x, |f x| ≤ C

/-- Preservation of a common bound on tests. -/
@[expose] def Contracts (μ : Draw A) := ∀ {f : A → ℝ} {b : ℝ}, Bdd b f → |μ f| ≤ b

/-- Independent samples in order. -/
@[expose] def many (μ : Draw A) : ℕ → Draw (List A)
  | 0, f => f []
  | l + 1, f => μ fun t ↦ many μ l fun ts ↦ f (t :: ts)

/-- Uniform averaging over the patterns of the given model. -/
@[expose] def labels (P : Policy d) (N : ℕ) (f : Bool → (Fin N → Signs d) → ℝ) :=
  E fair fun b ↦ E (iid (marks P) N) (f b)

/-- Average over the Poisson degree. -/
@[expose] def mixDegree (D : ℝ) (f : ℕ → ℝ) := ∑' j, pois D j * f j

/-- Distribution of a depth-`r` tree given by the recursive independent offspring rule. -/
@[expose] def tree (P : Policy d) (D : ℝ) : ℕ → Draw (Tree d)
  | 0, f => E fair fun b ↦ f (.node b [] [])
  | r + 1, f => mixDegree D fun N ↦ labels P N fun b s ↦
      many (tree P D r) (N * d) fun t ↦ f (.node b (List.ofFn s) t)

/-- Independent trees of specified depths. -/
@[expose] def forest (P : Policy d) (D : ℝ) : List ℕ → Draw (List (Tree d))
  | [], f => f []
  | r :: rs, f => tree P D r fun t ↦ forest P D rs fun ts ↦ f (t :: ts)

theorem many_congr (μ : Draw A) {n : ℕ} {f g : List A → ℝ}
    (h : ∀ x, x.length = n → f x = g x) : many μ n f = many μ n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [many, many]
    exact congrArg μ (funext fun a ↦ ih (fun t ht ↦ h (a :: t) (by simp [ht])))

theorem forest_append (P : Policy d) (D : ℝ) (r n : ℕ) (rs : List ℕ)
    (f : List (Tree d) → ℝ) :
    forest P D (List.replicate n r ++ rs) f =
      many (tree P D r) n (fun t ↦ forest P D rs fun u ↦ f (t ++ u)) := by
  induction n generalizing f with
  | zero => simp [many]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, forest, many]
    exact congrArg (tree P D r) (funext fun a ↦ ih (fun t ↦ f (a :: t)))

/-- Graft the first block onto a new root. -/
@[expose] def graft {N : ℕ} (b : Bool) (s : Fin N → Signs d) (t : List (Tree d)) :=
  Tree.node b (List.ofFn s) (t.take (N * d)) :: t.drop (N * d)

theorem forest_step (P : Policy d) (D : ℝ) (r : ℕ) (rs : List ℕ)
    (f : List (Tree d) → ℝ) :
    forest P D ((r + 1) :: rs) f = mixDegree D fun N ↦ labels P N fun b s ↦
      forest P D (List.replicate (N * d) r ++ rs) (f ∘ graft b s) := by
  rw [forest, tree]
  refine congrArg (mixDegree D) (funext fun N ↦ ?_)
  refine congrArg (labels P N) (funext fun b ↦ funext fun s ↦ ?_)
  rw [forest_append]
  refine many_congr _ fun t ht ↦ ?_
  simp only [Function.comp_apply, graft, ← ht, List.take_left, List.drop_left]

theorem finite_contracts [Fintype A] (p : CoreLaw.Dist A) : Contracts (E p) :=
  fun h ↦ (abs_E _ _).trans (E_le fun a _ ↦ h a)

theorem many_contracts {μ : Draw A} (h : Contracts μ) (n : ℕ) : Contracts (many μ n) := by
  induction n with
  | zero => exact fun hf ↦ hf []
  | succ n ih =>
    intro f b hf
    rw [many]
    exact h fun _ ↦ ih fun _ ↦ hf _

theorem mix_summable (hD : 0 ≤ D) {f : ℕ → ℝ} (hf : Bdd C f) :
    Summable (fun j ↦ pois D j * f j) := by
  refine Summable.of_norm_bounded ((pois_total D).summable.mul_right C) fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pois_nonneg hD j)]
  exact mul_le_mul_of_nonneg_left (hf _) (pois_nonneg hD j)

theorem mix_contracts (hD : 0 ≤ D) : Contracts (mixDegree D) := by
  intro f b hf
  have hs := mix_summable hD hf
  rw [mixDegree, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
  have ht := (pois_total D).mul_right b
  rw [one_mul] at ht
  refine (hs.norm.tsum_le_tsum ?_ ht.summable).trans_eq ht.tsum_eq
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pois_nonneg hD j)]
  exact mul_le_mul_of_nonneg_left (hf _) (pois_nonneg hD j)

theorem tree_contracts (P : Policy d) (hD : 0 ≤ D) (r : ℕ) : Contracts (tree P D r) := by
  induction r with
  | zero =>
    intro f b hf
    rw [tree]
    exact finite_contracts _ fun _ ↦ hf _
  | succ r ih =>
    intro f b hf
    rw [tree]
    exact mix_contracts hD fun _ ↦ finite_contracts _ fun _ ↦
      finite_contracts _ fun _ ↦ many_contracts ih _ fun _ ↦ hf _

theorem forest_contracts (P : Policy d) (hD : 0 ≤ D) (rs : List ℕ) :
    Contracts (forest P D rs) := by
  induction rs with
  | nil => exact fun h ↦ h []
  | cons r rs ih =>
    intro f b hf
    rw [forest]
    exact tree_contracts P hD r fun _ ↦ ih fun _ ↦ hf _

end

end

end Papers.arxiv_2611_05981.BallLimit
