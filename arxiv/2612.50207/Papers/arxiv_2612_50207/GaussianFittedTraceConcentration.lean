/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FittedTraceLipschitz
public import Papers.arxiv_2612_50207.GaussianTraceRows
public import Papers.arxiv_2612_50207.GaussianTraceChernoff
public import Papers.arxiv_2612_50207.GaussianSmoothApproxConcentration
public import Papers.arxiv_2612_50207.GaussianPosteriorCoupling
import Mathlib.Tactic

/-! # Gaussian concentration of the smoothed trace entries at fixed penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory ProbabilityTheory Matrix Real
open scoped NNReal Matrix.Norms.Frobenius

variable {n p q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
local notation "J" => Fin p ⊕ Fin q
local notation "Data" => Matrix (Fin n) J ℝ

private theorem measurable_frobenius_observable {f : Data → ℝ} (hf : Continuous f) :
    Measurable f := by
  let T : EuclideanSpace ℝ (Fin n × J) →ₗ[ℝ] Data :=
    { toFun := fun z i j ↦ z (i,j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let coords := fun U : Data ↦ WithLp.toLp 2 (fun k : Fin n × J ↦ U k.1 k.2)
  have hm : Measurable coords := by
    apply (show Measurable (WithLp.toLp 2 : ((Fin n × J) → ℝ) → _) by fun_prop).comp
    exact Measurable.of_eval fun k ↦ (measurable_pi_apply k.2).comp (measurable_pi_apply k.1)
  exact (hf.comp T.continuous_of_finiteDimensional).measurable.comp hm

/-- At either centering, the real smoothed trace entry concentrates about its own
expectation. The covariance can be singular. The constants depend only on the
joint covariance bound, the penalty floor, and the upper dimension ratio. -/
theorem gaussian_smoothedRidgeTraceMatrix_entry_tail (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Fin n → Ω → EuclideanSpace ℝ J) (m : EuclideanSpace ℝ J) (S : Matrix J J ℝ)
    (hS : S.PosSemidef) (hi : iIndepFun R P) (hlaw : ∀ k, HasLaw (R k) (multivariateGaussian m S) P)
    (hn : 0 < n) (dim : 2 ≤ Fintype.card J) {l x y η D M : ℝ}
    (hl : 0 < l) (hx : l ≤ x) (hy : l ≤ y) (hη : 0 < η) (hη' : η ≤ 1)
    (hD : ((p:ℝ)+q)/n ≤ D) (hM : 0 < M) (hSM : Matrix.instL2OpNormedAddCommGroup.norm S ≤ M)
    (c : Bool) (i j : Fin 2) :
    let F := fun ω ↦ smoothedRidgeTraceMatrix n (empiricalGram (ccaAnalysisRows R m c ω))
      dim x y η i j
    Integrable F P ∧ ∀ t : ℝ, 0 ≤ t →
      P.real {ω | t ≤ |F ω - ∫ w, F w ∂P|} ≤
        2 * exp (-(l/(18*π^2*D^2*M)) * n * η^4 * t^2) := by
  intro F
  have hpq : 0 < p+q := by simp only [Fintype.card_sum, Fintype.card_fin] at dim; omega
  have hpq' : 0 < (p:ℝ)+q := by exact_mod_cast hpq
  have hD' := (div_pos hpq' (Nat.cast_pos.mpr hn)).trans_le hD
  let raw := fun U : Data ↦ smoothedRidgeTraceMatrix n (empiricalGram
    (ccaAnalysisRows (fun k (V : Data) ↦ WithLp.toLp 2 (V k)) m c U)) dim x y η i j
  let G := raw ∘ gaussianTraceRows n m S
  let K := Real.toNNReal (6*D/(sqrt l * sqrt n * η^2)) * Real.toNNReal (sqrt M)
  have hraw := smoothedRidgeTraceMatrix_data_lipschitzWith m c dim hl hx hy hη hη' hD i j
  have hrows := (gaussianTraceRows_lipschitzWith n m S hS).weaken
    (Real.toNNReal_mono (sqrt_le_sqrt hSM))
  have hG : LipschitzWith K G := hraw.comp hrows
  have hdist : IdentDistrib F G P (stdGaussian (EuclideanSpace ℝ (Fin n × J))) :=
    (gaussianTraceRows_identDistrib P R m S hi hlaw).comp (u := raw)
      (measurable_frobenius_observable hraw.continuous)
  have ht := centered_tail_of_identDistrib_subgaussian hdist
    (hasSubgaussianMGF_centered_stdGaussian_of_lipschitz hG)
  refine ⟨ht.1, fun t h ↦ ?_⟩
  exact (ht.2 t h).trans_eq (congrArg (fun a ↦ 2 * exp a)
    (fittedTrace_gaussian_exponent hn hl hD' hM hη t))

/-- For the spherical one-pair model the joint covariance norm is at most two.
Consequently the tail exponent has a common constant for every signal strength
and every pair of unit population directions. -/
theorem SphericalDesign.gaussian_smoothedTrace_entry_tail
    (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Fin n → Ω → EuclideanSpace ℝ (Fin (p+1) ⊕ Fin (q+1)))
    (m : EuclideanSpace ℝ (Fin (p+1) ⊕ Fin (q+1)))
    (u : EuclideanSpace ℝ (Fin (p+1))) (v : EuclideanSpace ℝ (Fin (q+1)))
    {ρ : ℝ} (hu : ‖u‖=1) (hv : ‖v‖=1) (hρ : |ρ| ≤ 1)
    (hi : iIndepFun R P) (hlaw : ∀ k, HasLaw (R k) (multivariateGaussian m (covariance ρ u v)) P)
    (hn : 0 < n) {l x y η D : ℝ} (hl : 0 < l) (hx : l ≤ x) (hy : l ≤ y)
    (hη : 0 < η) (hη' : η ≤ 1) (hD : (((p+1:ℕ):ℝ)+(q+1:ℕ))/n ≤ D)
    (c : Bool) (i j : Fin 2) :
    let dim : 2 ≤ Fintype.card (Fin (p+1) ⊕ Fin (q+1)) := by simp; omega
    let F := fun ω ↦ smoothedRidgeTraceMatrix n (empiricalGram (ccaAnalysisRows R m c ω))
      dim x y η i j
    Integrable F P ∧ ∀ t : ℝ, 0 ≤ t →
      P.real {ω | t ≤ |F ω - ∫ w, F w ∂P|} ≤
        2 * exp (-(l/(36*π^2*D^2)) * n * η^4 * t^2) := by
  intro dim F
  have ht := gaussian_smoothedRidgeTraceMatrix_entry_tail P R m _
    (posterior_spherical_covariance_posSemidef u v ρ hu hv hρ) hi hlaw hn dim hl hx hy hη hη' hD
    (by norm_num : (0:ℝ)<2) (covariance_norm_le_two u v hu hv hρ) c i j
  have hc : (18:ℝ)*π^2*D^2*2 = 36*π^2*D^2 := by ring
  simpa only [hc] using ht

end Papers.arxiv_2612_50207
