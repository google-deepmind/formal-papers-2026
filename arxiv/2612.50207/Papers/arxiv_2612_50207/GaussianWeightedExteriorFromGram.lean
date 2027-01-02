/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FittedBulkGaussianMap
public import Papers.arxiv_2612_50207.RandomLevelTransport
public import Papers.arxiv_2612_50207.SchurWeightedExteriorGaussian
public import Papers.arxiv_2612_50207.SchurWeightedRestoration
import Mathlib.Tactic

/-! # The exterior Schur identity for the canonical Gaussian bulk measure -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- For a prescribed weak limit of the canonical noise Grams, the finite Schur
identity identifies the negative resolvent integral throughout the exterior. -/
theorem canonicalBulk_weightedResolvent_exterior
    (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n:ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n:ℝ)/n) atTop (𝓝 k)) (xn yn : ℕ → ℝ)
    (hxn : Tendsto xn atTop (𝓝 x)) (hyn : Tendsto yn atTop (𝓝 y))
    (μ : VectorMeasure ℝ Two)
    (hw : ∀ c, HasRidgeMatrixWeakLimit (fun n ↦ canonicalBulkLaw n (p n) (q n))
      (fun n ↦ canonicalBulkGram n (p n) (q n) c) xn yn μ)
    (hsupp : ∀ᵐ z ∂μ.variation, z ≤ (candidateEdgeValues g k (x,y)).1)
    {t : ℝ} (ht : (candidateEdgeValues g k (x,y)).1 < t) :
    let z := exteriorTracePair g k x y t
    dysonTraceMatrix t z.1 z.2 = dysonCoefficient t + dysonCoefficient t *
      (-(∫ᵛ z, (t-z)⁻¹ ∂•μ)) * dysonCoefficient t := by
  -- Realize the canonical noise coordinates by dropping one coordinate in each
  -- view of an independent Gaussian experiment. This permits reuse of the
  -- finite Schur identity on the restored design for the same weak limit μ.
  let u (n : ℕ) : EuclideanSpace ℝ (Fin (p n+1)) := EuclideanSpace.single 0 1
  let v (n : ℕ) : EuclideanSpace ℝ (Fin (q n+1)) := EuclideanSpace.single 0 1
  have hu (n : ℕ) : ‖u n‖ = 1 := by simp [u]
  have hv (n : ℕ) : ‖v n‖ = 1 := by simp [v]
  let E n := EuclideanSpace ℝ (Fin (p n+1) ⊕ Fin (q n+1))
  let γ (n : ℕ) := multivariateGaussian (0 : E n) (covariance 0 (u n) (v n))
  let P n := Measure.pi fun _ : Fin n ↦ γ n
  let R (n : ℕ) (i : Fin n) (d : Fin n → E n) := d i
  let (n : ℕ) : IsProbabilityMeasure (P n) := by dsimp only [P,γ]; infer_instance
  have hi (n : ℕ) : iIndepFun (R n) (P n) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hl (n : ℕ) (i : Fin n) : HasLaw (R n i) (γ n) (P n) :=
    (measurePreserving_eval (fun _ : Fin n ↦ γ n) i).hasLaw
  choose A B hA hB ha hb using fun n ↦ exists_aligned_view_frames (u n) (v n) (hu n) (hv n)
  let Z (n : ℕ) (ω : Fin n → E n) (i : Fin n) := reducedBulkRow (R n) 0 (A n) (B n) i ω
  have hZ (n : ℕ) : HasLaw (Z n) (canonicalBulkLaw n (p n) (q n)) (P n) :=
    reducedBulkSample_hasLaw (R n) 0 (u n) (v n) (hu n) (hv n) 0 (by norm_num)
      (hi n) (hl n) (A n) (B n) (hA n) (hB n) (ha n) (hb n)
  obtain ⟨D,hD⟩ := gaussian_paired_restoration_with_aligned_weak_limit
    P R (fun _ ↦ 0) u v hu hv (ρ := 0) (by norm_num) hi hl
    A B hA hB ha hb xn yn μ (by
      intro c
      have h : HasRidgeMatrixWeakLimitAtSize id (fun n ↦ canonicalBulkLaw n (p n) (q n))
          (fun n ↦ canonicalBulkGram n (p n) (q n) c) xn yn μ := hw c
      have lift := h.comp_hasLaw hZ
      intro f
      simpa only [id_eq, Z, canonicalBulkGram_reducedBulkRows] using lift f)
  exact D.schurWeightedExterior_of_FSW hFSW hg hk hx hy hp hq false xn yn hxn hyn μ
    (hD false) hsupp ht

end Papers.arxiv_2612_50207.SphericalDesign
