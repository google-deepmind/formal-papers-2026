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

public import Papers.arxiv_2611_05981.OrdinaryMartingale
public import Papers.arxiv_2611_05981.OrdinaryComparison

/-!
# Finite prior and posterior laws for the ordinary update
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

/-- Finite representation of a bit prior and a posterior with the correct conditional mean.
Multiple outcomes can represent the same pair. -/
structure Signal where
  /-- Outcomes of the experiment before taking the two observables. -/
  Sample : Type
  [finite : Fintype Sample]
  /-- Normalized probabilities of the outcomes. -/
  law : CoreLaw.Dist Sample
  /-- Marginal before the additional observation. -/
  prior : Sample → ℝ
  /-- Marginal after the additional observation. -/
  post : Sample → ℝ
  /-- The prior gives positive probability to both bit values. -/
  interior : ∀ x, prior x ∈ Set.Ioo (0 : ℝ) 1
  /-- Bounds on the posterior, including forced bits. -/
  unit : ∀ x, post x ∈ Set.Icc (0 : ℝ) 1
  /-- The conditional mean of the posterior is the prior. -/
  same : Same law prior post prior

attribute [instance] Signal.finite

variable {A : Type} {p : A → ℝ} {N d : ℕ}

theorem Signal.closed (X : Signal) (x : X.Sample) :
    X.prior x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self (X.interior x)

/-- Prior law with no additional observation. -/
@[expose] def quiet [Fintype A] (μ : CoreLaw.Dist A) (p : A → ℝ)
    (hp : ∀ x, p x ∈ Set.Ioo (0 : ℝ) 1) :
    Signal :=
  ⟨A, μ, p, p, hp, fun x ↦ Set.Ioo_subset_Icc_self (hp x), Same.refl _ _ _⟩

/-- Completely unbiased prior. -/
@[expose] def center := quiet fair (fun _ ↦ 1 / 2) (fun _ ↦ by constructor <;> norm_num)

/-- Normalizing factor for a star. -/
@[expose] def F (p : A → ℝ) (x : Fin N → Row A d) := normalizer (array p x) (labels x)

/-- Output marginal for the star, with the prescribed null-event convention. -/
@[expose] def root (p : A → ℝ) (x : Fin N → Row A d) := posterior (array p x) (labels x)

theorem F_nonneg (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1) (x : Fin N → Row A d) :
    0 ≤ F p x := add_nonneg (weight_mem _ _ _ (fun _ _ ↦ hp _)).1
      (weight_mem _ _ _ (fun _ _ ↦ hp _)).1

theorem F_pos (h₁ : 0 < d) (hp : ∀ a, p a ∈ Set.Ioo (0 : ℝ) 1)
    (x : Fin N → Row A d) : 0 < F p x :=
  add_pos (weight_pos h₁ _ _ _ (fun _ _ ↦ hp _)) (weight_pos h₁ _ _ _ (fun _ _ ↦ hp _))

/-- Tilt of the ordinary law by conditional acceptance. -/
@[expose] def tilt (X : Signal) (h₁ : 0 < d) (N : ℕ) :
    CoreLaw.Dist (Fin N → Row X.Sample d) where
  wt x := (iid (row X.law d) N).wt x * (F X.post x / F X.prior x)
  pos x := mul_nonneg ((iid (row X.law d) N).pos x)
    (div_nonneg (F_nonneg X.unit _) (F_pos h₁ X.interior _).le)
  total := by
    simpa only [mul_one, E_const] using! X.same.reweight X.interior h₁ N (fun _ ↦ 1)

theorem E_tilt (X : Signal) (h₁ : 0 < d) (f : (Fin N → Row X.Sample d) → ℝ) :
    E (tilt X h₁ N) f =
      E (iid (row X.law d) N) (fun x ↦ F X.post x / F X.prior x * f x) := by
  simp only [E, tilt, mul_assoc]

theorem prior_tilt (X : Signal) (h₁ : 0 < d) (N : ℕ) (f : ℝ → ℝ) :
    E (tilt X h₁ N) (fun x ↦ f (root X.prior x)) =
      E (iid (row X.law d) N) (fun x ↦ f (root X.prior x)) := by
  rw [E_tilt]
  exact X.same.reweight X.interior h₁ N (fun y ↦ f (posterior (values y) (labels y)))

end

end

end Papers.arxiv_2611_05981.Ordinary
