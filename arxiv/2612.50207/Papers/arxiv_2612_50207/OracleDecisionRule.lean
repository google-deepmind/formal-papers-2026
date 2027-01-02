/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FixedOrientationOracleLimit
public import Papers.arxiv_2612_50207.SphericalOracleUnitAction
import Mathlib.Tactic

/-! # Utility of the oracle ridge decision rule at fixed population directions -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp NormedSpace MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable (n p q : ℕ)
local notation "D" => SphericalSample n p q
local notation "Θ" => SphericalParameters p q
local notation "K[" ρ "]" => sphericalSamplingKernel n p q ρ
local notation "J[" ρ "]" => dataParameterLaw (sphericalDirectionPrior p q) K[ρ]
local notation "Q[" ρ "," c "]" => (fun z : D × Θ ↦
  sphericalOracleFreshScoreSquaredCorrelation n p q ρ (sphericalAnalysisSample c (Prod.fst z)) (Prod.snd z))
local notation "A[" ρ "," c "]" => (fun d : D ↦
  sphericalOracleUnitAction n p q ρ (sphericalAnalysisSample c d))
local notation "U[" ρ "," c "]" => (fun z : D × Θ ↦
  ⟪Subtype.val (Prod.fst (A[ρ,c] (Prod.fst z))), Subtype.val (Prod.fst (Prod.snd z))⟫^2 *
    ⟪Subtype.val (Prod.snd (A[ρ,c] (Prod.fst z))), Subtype.val (Prod.snd (Prod.snd z))⟫^2)

attribute [local irreducible] sphericalOracleFreshScoreSquaredCorrelation

private theorem measurable_score (ρ : ℝ) (c : Bool) : Measurable Q[ρ,c] := by
  let T (z : D × Θ) := (sphericalAnalysisSample c z.1,z.2)
  have hT : Measurable T :=
    ((measurable_sphericalAnalysisSample n p q c).comp measurable_fst).prodMk measurable_snd
  change Measurable (Function.uncurry (sphericalOracleFreshScoreSquaredCorrelation n p q ρ) ∘ T)
  exact (measurable_sphericalOracleFreshScoreSquaredCorrelation n p q ρ).comp hT

/-- At a fixed true orientation the completed unit action has the same alignment
utility as ordinary block normalization, almost surely. Both blocks are nonzero at
a positive leading root. -/
theorem spherical_oracle_unit_utility_eq_score_ae (hn : 2 ≤ n) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (c : Bool) (θ : Θ) :
    ∀ᵐ d ∂K[ρ] θ, U[ρ,c] (d,θ) = Q[ρ,c] (d,θ) / ρ^2 := by
  have ha : |ρ| < 1 := by rwa [abs_of_pos hρ]
  let pen (m : ℕ) := oracleRidgePenalty (((m+1:ℕ):ℝ)/n) ρ
  have hpens (m : ℕ) : 0 < pen m := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlt := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 ha)
    dsimp only [pen,oracleRidgePenalty]
    positivity
  filter_upwards [sphericalSamplingKernel_ae_leadingRidgeRoot_pos n p q ρ ha hn θ c] with d hd
  let z := sphericalAnalysisSample c d
  let S := empiricalGram (fun i ↦ (z i).ofLp)
  let k : Fin (Fintype.card (Fin (p+1) ⊕ Fin (q+1))) := ⟨0,by simp⟩
  obtain ⟨F, hr, hv⟩ := selectedRidgeBasis_spec S (empiricalGram_posSemidef _) (hpens p) (hpens q)
  have ht : 0 < F.root k := (hr k).symm ▸ hd _ _ (hpens p) (hpens q)
  have hu := hasUnitBlocks_of_ridge_eigenvector S F.metric_pos ht.ne' (F.basis k)
    (F.basis.ne_zero k) (F.eigen k)
  let w := sphericalOracleDirection n p q ρ z
  let x := toLp 2 (w ∘ Sum.inl)
  let y := toLp 2 (w ∘ Sum.inr)
  have hw : F.basis k = w := hv k
  rw [hw] at hu
  change ‖normalize x‖ = 1 ∧ ‖normalize y‖ = 1 at hu
  have hx : x ≠ 0 := by intro h; simpa [h] using hu.1
  have hy : y ≠ 0 := by intro h; simpa [h] using hu.2
  change _ = sphericalOracleFreshScoreSquaredCorrelation n p q ρ z θ / ρ^2
  rw [sphericalOracleFreshScoreSquaredCorrelation_eq]
  change ⟪unitBlock x,θ.1.val⟫^2 * ⟪unitBlock y,θ.2.val⟫^2 =
    (ρ^2 * ⟪normalize x,θ.1.val⟫^2 * ⟪normalize y,θ.2.val⟫^2) / ρ^2
  simp only [unitBlock, ite_eq_right hx, ite_eq_right hy]
  field_simp [hρ.ne']

attribute [local irreducible] sphericalOracleUnitAction

/-- For either observation convention the expected utility at every fixed orientation is
the spherical-prior mean fresh-score squared correlation divided by the squared signal. -/
theorem spherical_fixed_oracle_unit_utility_eq_prior (hn : 2 ≤ n) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (c : Bool) (θ : Θ) :
    (∫ d, U[ρ,c] (d,θ) ∂K[ρ] θ) = (∫ z, Q[ρ,c] z ∂J[ρ]) / ρ^2 := by
  let f := Q[ρ,c]
  have hf : Measurable f := measurable_score n p q ρ c
  have hθ : Measurable (fun d ↦ f (d,θ)) := hf.comp (measurable_id.prodMk measurable_const)
  have h := spherical_fixed_oracle_fresh_score_law n p q hn hρ.le hρ₁ c θ
  have mean : (∫ d, f (d,θ) ∂K[ρ] θ) = ∫ z, f z ∂J[ρ] := by
    calc
      _ = ∫ t, id t ∂(K[ρ] θ).map (fun d ↦ f (d,θ)) :=
        (integral_map hθ.aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = ∫ t, id t ∂J[ρ].map f := congrArg (fun μ : Measure ℝ ↦ ∫ t, id t ∂μ) h
      _ = _ := integral_map hf.aemeasurable measurable_id.aestronglyMeasurable
  calc
    _ = ∫ d, f (d,θ) / ρ^2 ∂K[ρ] θ :=
      integral_congr_ae (spherical_oracle_unit_utility_eq_score_ae n p q hn hρ hρ₁ c θ)
    _ = _ := (integral_div _ _).trans (congrArg (· / ρ^2) mean)

/-- Prior expected utility of the actual unit-valued oracle rule, including its
definition on exceptional samples. -/
theorem spherical_oracle_rule_utility_eq_prior_score (hn : 2 ≤ n) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (c : Bool) :
    sphericalRuleUtility n p q ρ c (sphericalOracleUnitAction n p q ρ) =
      (∫ z, Q[ρ,c] z ∂J[ρ]) / ρ^2 := by
  let a := A[ρ,c]
  let u := U[ρ,c]
  let f := Q[ρ,c]
  have ha : Measurable a := (measurable_sphericalOracleUnitAction n p q ρ).comp
    (measurable_sphericalAnalysisSample n p q c)
  have hu : Measurable u := by
    change Measurable (fun z : D × Θ ↦ ⟪(a z.1).1.val,z.2.1.val⟫^2 *
      ⟪(a z.1).2.val,z.2.2.val⟫^2)
    fun_prop
  have hf : Measurable f := measurable_score n p q ρ c
  have hs : MeasurableSet {z | u z = f z / ρ^2} := measurableSet_eq_fun hu (hf.div_const _)
  have hv : u =ᵐ[J[ρ]] (fun z ↦ f z / ρ^2) := by
    apply (ae_map_iff measurable_swap.aemeasurable hs).2
    apply Measure.ae_compProd_of_ae_ae (hs.preimage measurable_swap)
    exact .of_forall fun θ ↦ spherical_oracle_unit_utility_eq_score_ae n p q hn hρ hρ₁ c θ
  exact (integral_congr_ae hv).trans (integral_div _ _)

end Papers.arxiv_2612_50207
