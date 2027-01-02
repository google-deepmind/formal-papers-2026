/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FreshPopulationCorrelation
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! # Affine prediction of one fresh score from the other (Section 3) -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory ProbabilityTheory Matrix
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Mean squared prediction error for a given intercept and slope, under the fresh law. -/
noncomputable def affineScoreRisk (μ : Measure Ω) (X Y : Ω → ℝ) (a b : ℝ) : ℝ :=
  ∫ ω, (Y ω - a - b * X ω) ^ 2 ∂μ

/-- Completing the square separates the loss due to each choice of coefficient. -/
theorem affineScoreRisk_decomposition {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hx : 0 < Var[X; μ]) (a b : ℝ) :
    affineScoreRisk μ X Y a b =
      Var[Y; μ] - cov[X, Y; μ] ^ 2 / Var[X; μ] +
      Var[X; μ] * (b - cov[X, Y; μ] / Var[X; μ]) ^ 2 +
      ((∫ ω, Y ω ∂μ) - a - b * ∫ ω, X ω ∂μ) ^ 2 := by
  let U := fun ω ↦ Y ω - a
  let V := fun ω ↦ b * X ω
  have hU : MemLp U 2 μ := hY.sub (memLp_const a)
  have hV : MemLp V 2 μ := hX.const_mul b
  have hR : MemLp (fun ω ↦ U ω - V ω) 2 μ := hU.sub hV
  have hr := variance_eq_sub hR
  change Var[fun ω ↦ U ω - V ω; μ] =
    affineScoreRisk μ X Y a b - (∫ ω, U ω - V ω ∂μ) ^ 2 at hr
  rw [variance_fun_sub hU hV, integral_sub (hU.integrable one_le_two) (hV.integrable one_le_two)]
    at hr
  dsimp only [U, V] at hr
  rw [variance_sub_const hY.aestronglyMeasurable, variance_const_mul, covariance_const_mul_right,
    covariance_sub_const_left (hY.integrable one_le_two), covariance_comm Y X,
    integral_sub (hY.integrable one_le_two) (integrable_const _), integral_const_mul] at hr
  simp only [integral_const, probReal_univ, one_smul] at hr
  rw [show affineScoreRisk μ X Y a b = _ from (eq_sub_iff_add_eq.mp hr).symm]
  field_simp [hx.ne']
  ring

/-- The optimal intercept and slope attain the minimum, for every square-integrable score pair. -/
theorem affineScoreRisk_minimizer {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hx : 0 < Var[X; μ]) :
    let b := cov[X, Y; μ] / Var[X; μ]
    let a := (∫ ω, Y ω ∂μ) - b * ∫ ω, X ω ∂μ
    affineScoreRisk μ X Y a b = Var[Y; μ] - cov[X, Y; μ] ^ 2 / Var[X; μ] ∧
      ∀ a' b', affineScoreRisk μ X Y a b ≤ affineScoreRisk μ X Y a' b' := by
  intro b a
  have hopt : affineScoreRisk μ X Y a b = _ := affineScoreRisk_decomposition hX hY hx a b
  have hb : b - cov[X, Y; μ] / Var[X; μ] = 0 := sub_self _
  have ha : (∫ ω, Y ω ∂μ) - a - b * (∫ ω, X ω ∂μ) = 0 := by dsimp only [a]; ring
  rw [ha, hb] at hopt
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hopt
  refine ⟨hopt, fun a' b' ↦ ?_⟩
  rw [hopt, affineScoreRisk_decomposition hX hY hx]
  linarith only [mul_nonneg hx.le (sq_nonneg (b' - cov[X, Y; μ] / Var[X; μ])),
    sq_nonneg ((∫ ω, Y ω ∂μ) - a' - b' * ∫ ω, X ω ∂μ)]

/-- The normalized minimum prediction risk is one minus squared Pearson correlation. -/
theorem affineScoreRisk_iInf_div_variance {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hx : 0 < Var[X; μ]) (hy : 0 < Var[Y; μ]) :
    (⨅ p : ℝ × ℝ, affineScoreRisk μ X Y p.1 p.2) / Var[Y; μ] =
      1 - cov[X, Y; μ] ^ 2 / (Var[X; μ] * Var[Y; μ]) := by
  let b := cov[X, Y; μ] / Var[X; μ]
  let a := (∫ ω, Y ω ∂μ) - b * ∫ ω, X ω ∂μ
  obtain ⟨hopt, hmin⟩ := affineScoreRisk_minimizer hX hY hx
  have hleast : IsLeast (Set.range fun p : ℝ × ℝ ↦ affineScoreRisk μ X Y p.1 p.2)
      (affineScoreRisk μ X Y a b) := by
    refine ⟨⟨(a, b), rfl⟩, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact hmin p.1 p.2
  rw [iInf, hleast.csInf_eq, show affineScoreRisk μ X Y a b = _ from hopt]
  field_simp [hx.ne', hy.ne']

/-- Interchanging the fitted views preserves the normalized minimum risk. -/
theorem affineScoreRisk_iInf_swap {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hx : 0 < Var[X; μ]) (hy : 0 < Var[Y; μ]) :
    (⨅ p : ℝ × ℝ, affineScoreRisk μ X Y p.1 p.2) / Var[Y; μ] =
      (⨅ p : ℝ × ℝ, affineScoreRisk μ Y X p.1 p.2) / Var[X; μ] := by
  rw [affineScoreRisk_iInf_div_variance hX hY hx hy, affineScoreRisk_iInf_div_variance hY hX hy hx,
    covariance_comm Y X, mul_comm (Var[Y; μ]) (Var[X; μ])]

/-- Equation (prediction-interpretation) for a fit evaluated on an independent observation.
The conditional law agrees with the fresh law on one event for all coefficient choices. -/
theorem conditionalFreshScoreRisk_iInf_eq_one_sub_scoreCorrSq {D T : Type*} {p q : ℕ}
    [MeasurableSpace D] [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]
    {ν : Measure T} [IsProbabilityMeasure ν] {d : Ω → D} {z : Ω → T}
    (hd : AEMeasurable d μ) (hz : AEMeasurable z μ) (hlaw : μ.map z = ν)
    (hind : IndepFun d z μ) {X : T → Fin p → ℝ} {Y : T → Fin q → ℝ}
    (hX : ∀ j, MemLp (fun s ↦ X s j) 2 ν) (hY : ∀ j, MemLp (fun s ↦ Y s j) 2 ν) :
    ∀ᵐ data ∂μ.map d, ∀ (a : Fin p → ℝ) (b : Fin q → ℝ),
      let κ := condDistrib z d μ data
      let F := fun s ↦ a ⬝ᵥ X s
      let H := fun s ↦ b ⬝ᵥ Y s
      0 < Var[F; κ] → 0 < Var[H; κ] →
        (⨅ c : ℝ × ℝ, affineScoreRisk κ F H c.1 c.2) / Var[H; κ] =
          1 - scoreCorrSq (scoreCovarianceBlock ν X X) (scoreCovarianceBlock ν X Y)
            (scoreCovarianceBlock ν Y Y) a b := by
  filter_upwards [condDistrib_independent_fresh hd hz hlaw hind] with data hdata
  intro a b
  dsimp only
  rw [hdata, Kernel.const_apply]
  intro hx hy
  rw [affineScoreRisk_iInf_div_variance (memLp_linearScore hX a) (memLp_linearScore hY b) hx hy,
    freshScoreCorrSq_eq_scoreCorrSq hX hY a b]

end Papers.arxiv_2612_50207
