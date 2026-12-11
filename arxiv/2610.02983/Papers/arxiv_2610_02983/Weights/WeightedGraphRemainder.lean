module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Weights.TimeL2Multiplier
public import Papers.arxiv_2610_02983.Weights.FrozenTemporalPerturbation
public import Papers.arxiv_2610_02983.Continuous.FrozenContinuousGraph

/-! A weighted frozen graph estimate with the exact spatial commutator left
visible. The temporal perturbation is absorbed with thresholds uniform in T.
The weighted graph representative is constructed from A1/A2 in the next module. -/
public noncomputable section

open MeasureTheory
namespace Papers.arxiv_2610_02983.SpatialProfile
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ν : Measure Ω} (ρ : SpatialProfile ν) (g : TimeGrid) (w : TimeWeight) (τ : ℝ)
  (hq : AEStronglyMeasurable w.q g.timeMeasure)

theorem timeMap_commute_multiplier (μ : BoundedMultiplier g.timeMeasure)
    (u : Lp (Lp E 2 ν) 2 g.timeMeasure) :
    ρ.timeMap g w τ hq (μ.map u) = μ.map (ρ.timeMap g w τ hq u) := by
  apply Lp.ext
  filter_upwards [ρ.timeMap_ae g w τ hq (μ.map u), μ.map_ae u,
    μ.map_ae (ρ.timeMap g w τ hq u), ρ.timeMap_ae g w τ hq u] with t h1 h2 h3 h4
  rw [h1,h2,h3,h4,BoundedMultiplier.map_smul]

end Papers.arxiv_2610_02983.SpatialProfile
namespace Papers.arxiv_2610_02983
/-- Linear algebra used for the actual evolution fields below. -/
theorem linear_evolution_residual {X : Type*} [AddCommGroup X] [Module ℝ X]
    (M : X →ₗ[ℝ] X) (s : ℝ) (B d a b c : X) :
    s • (B + M d) + a + M c = M (s • d + b + c) + (a - M b) + s • B := by
  simp only [map_add, map_smul, smul_add]
  abel
end Papers.arxiv_2610_02983
namespace Papers.arxiv_2610_02983.CoerciveForm
variable {Ω E V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] {ν : Measure Ω}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (b : CoerciveForm (Lp E 2 ν) V) (ρ : SpatialProfile ν)

omit ρ [CompleteSpace E] in
/-- Algebra on the actual graph classes; no scalar proxy for a field is introduced. -/
theorem weighted_evolution_identity (g : TimeGrid) (s : Orientation)
    (μ : BoundedMultiplier g.timeMeasure)
    (M : Lp (Lp E 2 ν) 2 g.timeMeasure →ₗ[ℝ] Lp (Lp E 2 ν) 2 g.timeMeasure)
    (p q : b.PeriodicGraph g) (B : Lp (Lp E 2 ν) 2 g.timeMeasure)
    (hv : g.pathL2 q.path = M (g.pathL2 p.path))
    (hd : q.derivative = B + M p.derivative)
    (hcomm : M (μ.map (g.pathL2 p.path)) = μ.map (M (g.pathL2 p.path))) :
    b.evolution g s μ q =
      M (b.evolution g s μ p) + (q.operatorImage - M p.operatorImage) + s.sign • B := by
  change s.sign • q.derivative + q.operatorImage + μ.map (g.pathL2 q.path) =
    M (s.sign • p.derivative + p.operatorImage + μ.map (g.pathL2 p.path)) + _ + _
  rw [hd,hv,← hcomm]
  exact linear_evolution_residual M s.sign B p.derivative q.operatorImage p.operatorImage (μ.map
      (g.pathL2 p.path))

private theorem sum_of_three_norm_bounds {x y z r : ℝ} (hr : 0 ≤ r)
    (hs : x ^ 2 + y ^ 2 + z ^ 2 ≤ 16 * r ^ 2) : x + y + z ≤ 12 * r := by
  have h₁ : x ≤ 4 * r := by nlinarith only [hs, sq_nonneg y, sq_nonneg z, hr]
  have h₂ : y ≤ 4 * r := by nlinarith only [hs, sq_nonneg x, sq_nonneg z, hr]
  have h₃ : z ≤ 4 * r := by nlinarith only [hs, sq_nonneg x, sq_nonneg y, hr]
  linarith

private theorem absorb_graph_norms {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p₁ p₂ q₁ q₂ Z B F R e : X) (s : ℝ) (hs : |s| = 1) (hd : q₁ = B + p₁)
    (hR : R = q₂ - p₂) (he : e = F + R + s • B)
    (hB : ‖B‖ ≤ (1 / 24) * ‖Z‖) (hG : ‖q₁‖ + ‖q₂‖ + ‖Z‖ ≤ 12 * ‖e‖) :
    ‖p₁‖ + ‖p₂‖ + ‖Z‖ ≤ 30 * (‖F‖ + ‖R‖) := by
  have heN : ‖e‖ ≤ ‖F‖ + ‖R‖ + ‖B‖ := by
    rw [he]
    have h := norm_add_le (F + R) (s • B)
    rw [norm_smul, Real.norm_eq_abs, hs, one_mul] at h
    exact h.trans (add_le_add (norm_add_le F R) le_rfl)
  have hp₁ : p₁ = q₁ - B := by rw [hd]; abel
  have hp₂ : p₂ = q₂ - R := by rw [hR]; abel
  have h₁ : ‖p₁‖ ≤ ‖q₁‖ + ‖B‖ := hp₁ ▸ norm_sub_le _ _
  have h₂ : ‖p₂‖ ≤ ‖q₂‖ + ‖R‖ := hp₂ ▸ norm_sub_le _ _
  linarith [norm_nonneg q₁, norm_nonneg q₂, norm_nonneg F, norm_nonneg R]

/-- No graph estimate is a premise. The only two equalities identify the value
and derivative of the actual weighted graph trajectory; its construction uses
A1/A2 separately. The remaining operator difference is the real commutator. -/
theorem weighted_frozen_graph_remainder_uniform (m : ℕ) (hm : 0 < m)
    (β τStar : ℝ) (hβ : 0 < β) (hτStar : 0 ≤ τStar) :
    ∃ L₀ δ : ℝ, 1 ≤ L₀ ∧ 0 < δ ∧
      ∀ (g : TimeGrid) (s extension : Orientation) (w : TimeWeight)
        (h : TimeWeightRegularity w g β) (L τ : ℝ),
        L₀ ≤ L → g.dt*w.max^2 ≤ δ → |τ| ≤ τStar →
        ∀ p q : b.PeriodicGraph g,
        let M := ρ.timeMap g w τ h.aestronglyMeasurable
        let μ := extension.frozenMultiplier g (fun i => (L*w.nodes g i)^(2*m))
        let B := (ρ.memLp_logDerivativeAction h τ (Lp.memLp (g.pathL2 q.path))).toLp
          (fun t => ρ.logDerivativeAction h τ t (g.pathL2 q.path t))
        g.pathL2 q.path = M (g.pathL2 p.path) → q.derivative = B + M p.derivative →
          ‖M p.derivative‖ + ‖M p.operatorImage‖ + ‖μ.map (M (g.pathL2 p.path))‖ ≤
            30*(‖M (b.evolution g s μ p)‖ + ‖q.operatorImage - M p.operatorImage‖) := by
  have hsolvability := b.frozen_periodic_uniform m hm β hβ
  let L₁ := hsolvability.choose
  let δ₁ := hsolvability.choose_spec.choose
  have hL₁ := hsolvability.choose_spec.choose_spec.1
  have hδ₁ := hsolvability.choose_spec.choose_spec.2.1
  have hsolve := hsolvability.choose_spec.choose_spec.2.2
  have hsmallness := ρ.logDerivative_frozen_small_uniform
    (E := E) m hm β τStar (1/24) hβ hτStar (by norm_num)
  let L₂ := hsmallness.choose
  let δ₂ := hsmallness.choose_spec.choose
  have hL₂ := hsmallness.choose_spec.choose_spec.1
  have hδ₂ := hsmallness.choose_spec.choose_spec.2.1
  have hsmall := hsmallness.choose_spec.choose_spec.2.2
  refine ⟨max L₁ L₂,min δ₁ δ₂,hL₁.trans (le_max_left _ _),lt_min hδ₁ hδ₂,?_⟩
  intro g s extension w h L τ hL hmesh hτ p q M μ B hv hd
  let R := q.operatorImage - M p.operatorImage
  let F := M (b.evolution g s μ p)
  have hB : ‖B‖ ≤ (1/24)*‖μ.map (g.pathL2 q.path)‖ :=
    hsmall g extension w h L τ ((le_max_right _ _).trans hL)
      (hmesh.trans (min_le_right _ _)) hτ _
  have hs : |s.sign| = 1 := by cases s <;> norm_num [Orientation.sign]
  have hcomm := ρ.timeMap_commute_multiplier g w τ h.aestronglyMeasurable μ (g.pathL2 p.path)
  change M (μ.map (g.pathL2 p.path)) = μ.map (M (g.pathL2 p.path)) at hcomm
  have he : b.evolution g s μ q = F + R + s.sign • B :=
    b.weighted_evolution_identity g s μ M p q B hv hd hcomm
  obtain ⟨r,hr,hu⟩ := hsolve g s extension w h L ((le_max_left _ _).trans hL)
    (hmesh.trans (min_le_left _ _)) (b.evolution g s μ q)
  have hn : ∀ᵐ t ∂g.timeMeasure, 0 ≤ μ.value t := Filter.Eventually.of_forall fun t => by
    change 0 ≤ extension.extension g (fun i => (L*w.nodes g i)^(2*m)) t
    cases extension <;> exact (even_two_mul m).pow_nonneg _
  have hrq : r = q := b.evolution_injective g s μ hn hr.1
  rw [hrq] at hr
  have hG : ‖q.derivative‖ + ‖q.operatorImage‖ + ‖μ.map (g.pathL2 q.path)‖ ≤
      12*‖b.evolution g s μ q‖ := by
    exact sum_of_three_norm_bounds (norm_nonneg _) hr.2
  rw [← hv]
  exact absorb_graph_norms _ _ _ _ _ B F R _ s.sign hs hd rfl he hB hG

end Papers.arxiv_2610_02983.CoerciveForm
