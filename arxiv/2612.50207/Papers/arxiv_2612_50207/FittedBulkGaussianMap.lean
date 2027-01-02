/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianBulkTransformRows
public import Papers.arxiv_2612_50207.ReducedCenteredBulkGram

/-! # Canonical noise rows in the full rank-one Gaussian model -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix MeasureTheory ProbabilityTheory

variable {n p q : ℕ} {Ω : Type*}
local notation "I" => Fin (p+1) ⊕ Fin (q+1)

/-- Aligning the population directions and dropping their coordinates leaves the
canonical product Gaussian law on the original sample space. -/
theorem reducedBulkSample_hasLaw [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (R : Fin n → Ω → EuclideanSpace ℝ I) (m : EuclideanSpace ℝ I)
    (u : EuclideanSpace ℝ (Fin (p+1))) (v : EuclideanSpace ℝ (Fin (q+1)))
    (hu : ‖u‖=1) (hv : ‖v‖=1) (ρ : ℝ) (hρ : |ρ| < 1) (hi : iIndepFun R P)
    (hl : ∀ i, HasLaw (R i) (multivariateGaussian m (covariance ρ u v)) P)
    (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ) (B : Matrix (Fin (q+1)) (Fin (q+1)) ℝ)
    (hA : Aᵀ*A=1) (hB : Bᵀ*B=1)
    (ha : Aᵀ *ᵥ u = Pi.single 0 1) (hb : Bᵀ *ᵥ v = Pi.single 0 1) :
    HasLaw (fun ω i ↦ reducedBulkRow R m A B i ω) (canonicalBulkLaw n p q) P := by
  obtain ⟨hind,hrow⟩ := reducedBulkRow_gaussian R m u v hu hv ρ hρ hi hl A B hA hB ha hb
  exact hind.hasLaw_pi hrow

/-- The canonical Gram is the reduced Gram to which the pencil interlacing bound applies. -/
theorem canonicalBulkGram_reducedBulkRows
    (R : Fin n → Ω → EuclideanSpace ℝ I) (m : EuclideanSpace ℝ I)
    (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ) (B : Matrix (Fin (q+1)) (Fin (q+1)) ℝ)
    (c : Bool) (ω : Ω) :
    canonicalBulkGram n p q c (fun i ↦ reducedBulkRow R m A B i ω) =
      bulkGram n (fromCols (ccaAnalysisRows (reducedBulkXRow R m A B) 0 c ω)
        (ccaAnalysisRows (reducedBulkYRow R m A B) 0 c ω)) := by
  rfl

/-- For either choice of centering the canonical Gram of these rows is the actual
noise Gram of the full data. Both Grams use the original divisor. -/
theorem canonicalBulkGram_reducedBulkSample
    (R : Fin n → Ω → EuclideanSpace ℝ I) (m : EuclideanSpace ℝ I)
    (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ) (B : Matrix (Fin (q+1)) (Fin (q+1)) ℝ)
    (c : Bool) (ω : Ω) :
    canonicalBulkGram n p q c (fun i ↦ reducedBulkRow R m A B i ω) =
      empiricalGram (bulkRows (ccaAnalysisRows R m c ω * frame A B)) := by
  exact (canonicalBulkGram_reducedBulkRows R m A B c ω).trans
    (congrArg (bulkGram n) (reducedBulk_analysisRows R m A B c ω))

end Papers.arxiv_2612_50207.SphericalDesign
