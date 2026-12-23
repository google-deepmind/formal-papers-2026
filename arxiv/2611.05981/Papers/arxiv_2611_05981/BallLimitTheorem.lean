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

public import Papers.arxiv_2611_05981.BallLimitForward

/-!
# Lemma 2.4 for the ordinary, planted and one-true models
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw Augmentation Filter
open scoped Topology

open scoped NNReal

variable {d : ℕ} {α : ℝ}

/-- Joint total variation for any fixed list of marked balls, and convergence
in probability of the empirical distribution tested against each bounded
observable. The finite formula sizes are indexed by their excess over
`d + 1`, which drops only the inadmissible sizes. -/
structure LocalLimit (P : Policy d) (α D : ℝ) : Prop where
  fixed : ∀ (C : ℝ), 0 ≤ C → ∀ (rs : List ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ i in density α, ∀ (I : List (Vertex d i))
      (f : Graph d i → Assignment (size d i.1) → ℝ) (g : List (Tree d) → ℝ),
      I.length = rs.length → I.Nodup → Uniform C f → Bdd C g → Compatible rs I [] f g →
      |finite P i f - forest P D rs g| < ε
  empirical : ∀ (C : ℝ), 0 ≤ C → ∀ (r : ℕ) (δ ε : ℝ), 0 < δ → 0 < ε →
    ∀ᶠ i in density α, ∀ T : TestAt d r C i, failure P α δ T < ε
  poissonized : ∀ (L : ℕ → ℝ), (∀ t, 0 ≤ L t) →
    Tendsto (fun t ↦ L t / size d t) atTop (𝓝 α) →
    ∀ (C : ℝ), 0 ≤ C → ∀ (rs : List ℕ) (ε : ℝ), 0 < ε →
      ∀ᶠ t in atTop, ∀ (I : List (Fin (size d t)))
        (f : Graph d (t, 0) → Assignment (size d t) → ℝ) (g : List (Tree d) → ℝ),
        I.length = rs.length → I.Nodup → Uniform C f → Bdd C g → Compatible rs I [] f g →
        |poisson P t (L t) f - forest P D rs g| < ε
  empirical_poisson : ∀ (L : ℕ → ℝ), (∀ t, 0 ≤ L t) →
    Tendsto (fun t ↦ L t / size d t) atTop (𝓝 α) →
    ∀ (C : ℝ), 0 ≤ C → ∀ (r : ℕ) (δ ε : ℝ), 0 < δ → 0 < ε →
      ∀ᶠ t in atTop, ∀ T : ∀ j, TestAt d r C (t, j),
        mixDegree (L t) (fun j ↦ failure P α δ (T j)) < ε

theorem exchangeable (P : Policy d) (hα : 0 ≤ α) : LocalLimit P α (rate d α) where
  fixed _ hC rs _ hε := forest_limit _ hα hC rs hε
  empirical _ hC r _ _ hδ hε := empirical_limit _ hα hC r hδ hε
  poissonized _ hL hr _ hC rs _ hε :=
    poisson_forest _ hα hC tendsto_id hL hr rs hε
  empirical_poisson _ hL hr _ hC r _ _ hδ hε :=
    poisson_empirical _ hα hC tendsto_id hL hr r hδ hε

/-- The rate per satisfying truth pattern. -/
@[expose] def plantedRate (d : ℕ) (α : ℝ) := rate d α / (2 ^ (d + 1) - 1)

/-- The three assertions use the same forest comparison. The precise
identifications with the finite models are `ordinary_fixed`, `planted_fixed`,
`planted_joint`, and `support_signed`. In the planted case `signedBag` changes
marks to signs for any assignment. -/
theorem poisson_local_limit (d : ℕ) (hα : 0 ≤ α) (a : ℝ≥0) :
    LocalLimit (ordinary d) α (((d : ℝ) + 1) * α) ∧
    LocalLimit (planted d) α ((2 ^ (d + 1) - 1) * plantedRate d α) ∧
    LocalLimit (one d) a (((d : ℝ) + 1) * a) := by
  have hp : 1 < (2 : ℝ) ^ (d + 1) := one_lt_pow₀ (by norm_num) (by omega)
  rw [plantedRate, mul_div_cancel₀ _ (sub_pos.mpr hp).ne']
  exact ⟨exchangeable _ hα, exchangeable _ hα, exchangeable _ a.coe_nonneg⟩

theorem support_density (d : ℕ) (a : ℝ≥0) :
    Tendsto (fun t ↦ (size d t : ℝ) * a / size d t) atTop (𝓝 (a : ℝ)) := by
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun t ↦ ?_)
  exact (mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (positive d t).ne')).symm

theorem support_balls (d : ℕ) (a : ℝ≥0) (rs : List ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ (I : List (Fin (size d t))) (x : Assignment (size d t))
      (Q : Instance (size d t) (d + 1) → Prop) (G : List (Tree d) → Prop),
      I.length = rs.length → I.Nodup →
      Compatible rs I [] (fun F _ ↦ PoissonSupport.hit Q (signedBag x F))
        (PoissonSupport.hit G) →
      |(PoissonSupport.law (fits d t) a).real
        {ω | Q (bag (PoissonSupport.realized x ω))} -
        forest (one d) (rate d a) rs (PoissonSupport.hit G)| < ε := by
  have ht := (exchangeable (one d) a.coe_nonneg).poissonized _
    (fun t ↦ mul_nonneg (Nat.cast_nonneg (size d t)) a.coe_nonneg)
    (support_density d a) 1 zero_le_one rs ε hε
  filter_upwards [ht] with t h
  intro I x Q G hl hn he
  have hh {A : Type} (R : A → Prop) : Bdd 1 (PoissonSupport.hit R) :=
    fun _ ↦ by unfold PoissonSupport.hit; split <;> norm_num
  have hx := h I (fun F _ ↦ PoissonSupport.hit Q (signedBag x F)) _ hl hn
    (fun _ _ ↦ hh Q _) (hh G) he
  rw [support_signed]
  simp only [poisson, finite, E_const] at hx
  exact hx

end

end

end Papers.arxiv_2611_05981.BallLimit
