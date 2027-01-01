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

public import Papers.arxiv_2611_05981.OrdinaryStep

/-!
# Finite mixtures of experiments and revelation of a boundary bit
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {A : Type} [Fintype A] {B : A → Type} [∀ a, Fintype (B a)]

/-- Keep the choice of experiment as well as its outcome. -/
@[expose] def mixture (μ : CoreLaw.Dist A) (ν : ∀ a, CoreLaw.Dist (B a)) :
    CoreLaw.Dist (Σ a, B a) where
  wt z := μ.wt z.1 * (ν z.1).wt z.2
  pos z := mul_nonneg (μ.pos _) ((ν _).pos _)
  total := by
    rw [Fintype.sum_sigma]
    refine Eq.trans (sum_congr rfl (g := μ.wt) fun a _ ↦ ?_) μ.total
    change ∑ y, μ.wt a * (ν a).wt y = μ.wt a
    rw [← mul_sum, (ν a).total, mul_one]

theorem E_mixture (μ : CoreLaw.Dist A) (ν : ∀ a, CoreLaw.Dist (B a)) (f : (Σ a, B a) → ℝ) :
    E (mixture μ ν) f = E μ (fun a ↦ E (ν a) fun b ↦ f ⟨a, b⟩) := by
  simp only [E, mixture, Fintype.sum_sigma, mul_sum, mul_assoc]

/-- Mixture of prior-posterior experiments. -/
@[expose] def mix (μ : CoreLaw.Dist A) (X : A → Signal) : Signal where
  Sample := Σ a, (X a).Sample
  law := mixture μ fun a ↦ (X a).law
  prior z := (X z.1).prior z.2
  post z := (X z.1).post z.2
  interior _ := (X _).interior _
  unit _ := (X _).unit _
  same := by
    intro f
    rw [E_mixture, E_mixture]
    exact E_congr fun a _ ↦ (X a).same f

/-- Test the two marginals together. -/
@[expose] def Signal.test (X : Signal) (f : ℝ → ℝ → ℝ) :=
  E X.law fun a ↦ f (X.prior a) (X.post a)

theorem mix_test (μ : CoreLaw.Dist A) (X : A → Signal) (f : ℝ → ℝ → ℝ) :
    (mix μ X).test f = E μ (fun a ↦ (X a).test f) := by
  unfold Signal.test mix
  rw [E_mixture]

/-- Experiment in which the additional information is the bit itself. -/
@[expose] def bitLaw (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) : Signal where
  Sample := Bool
  law := bern p (Set.Ioo_subset_Icc_self hp)
  prior _ := p
  post b := if b then 1 else 0
  interior _ := hp
  unit b := by cases b <;> simp
  same := by
    intro f
    simp [E, bern, signed]
    ring

/-- Initialize the ordinary recursion at depth zero with the root value observed. -/
@[expose] def reveal (X : Signal) :=
  mix X.law fun a ↦ bitLaw (X.prior a) (X.interior a)

theorem reveal_test (X : Signal) (f : ℝ → ℝ → ℝ) :
    (reveal X).test f = E X.law (fun a ↦ X.prior a * f (X.prior a) 1 +
      (1 - X.prior a) * f (X.prior a) 0) := by
  rw [reveal, mix_test]
  refine E_congr fun a _ ↦ ?_
  change E (bern (X.prior a) (X.closed a)) (fun b ↦ f (X.prior a) (if b then 1 else 0)) = _
  simp [E, bern, signed]

theorem reveal_prior (X : Signal) (f : ℝ → ℝ) :
    E (reveal X).law (fun a ↦ f ((reveal X).prior a)) = E X.law (fun a ↦ f (X.prior a)) := by
  rw [reveal, mix, E_mixture]
  exact E_congr fun a _ ↦ E_const (bern (X.prior a) (X.closed a)) (f (X.prior a))

end

end

end Papers.arxiv_2611_05981.Ordinary
