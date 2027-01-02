/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ReducedCenteredBulkGram
public import Papers.arxiv_2612_50207.RestoredNoiseGram
public import Papers.arxiv_2612_50207.CutoffSmoothedTrace
public import Papers.arxiv_2612_50207.FittedBulkEdgeEstimates
public import Papers.arxiv_2612_50207.FittedLeadingRootLimit
public import Papers.arxiv_2612_50207.SchurWeightedBoundaryIntegral
public import Papers.arxiv_2612_50207.SphericalEmpiricalSchur
import Mathlib.Tactic

/-! # Identifying the restored Gaussian noise Gram in prescribed aligned frames -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix MeasureTheory ProbabilityTheory WithLp
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "K" n => Fin (p n) ⊕ Fin (q n)
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

variable (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (p n+1) ⊕ Fin (q n+1)))
    (m : ∀ n, EuclideanSpace ℝ (Fin (p n+1) ⊕ Fin (q n+1)))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖=1) (hv : ∀ n, ‖v n‖=1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (m n) (covariance ρ (u n) (v n))) (P n))
    (A : ∀ n, Matrix (Fin (p n+1)) (Fin (p n+1)) ℝ)
    (B : ∀ n, Matrix (Fin (q n+1)) (Fin (q n+1)) ℝ)
    (hA : ∀ n, (A n)ᵀ * A n = 1) (hB : ∀ n, (B n)ᵀ * B n = 1)
    (ha : ∀ n, (A n)ᵀ *ᵥ u n = Pi.single 0 1) (hb : ∀ n, (B n)ᵀ *ᵥ v n = Pi.single 0 1)

include hu hv hρ hi hl hA hB ha hb

/-- The paired restoration can use the prescribed population-aligned frames.
Its noise Gram is exactly the Gram of the observed nonsignal columns for either
treatment of the mean. Sample centering uses n−1 contrasts and divisor n. -/
theorem gaussian_paired_restoration_aligned_grams :
    let X := fun c n ↦ ccaAnalysisRows (reducedBulkXRow (R n) (m n) (A n) (B n)) 0 c
    let Y := fun c n ↦ ccaAnalysisRows (reducedBulkYRow (R n) (m n) (A n) (B n)) 0 c
    ∃ D : PairedBulkRestoration P (fun c n ↦ ccaAnalysisRows (R n) (m n) c) ρ,
      (∀ n, D.rotation n = frame (A n) (B n)) ∧
      ∀ c n (ω : Ω n), bulkGram n (D.noise c n ω) = bulkGram n (fromCols (X c n ω) (Y c n ω)) := by
  intro X Y
  let U n := frame (A n) (B n)
  let T := fun c n ↦ ccaAnalysisRows (R n) (m n) c
  have hOrth n : (U n)ᵀ * U n = 1 := by
    simp [U, frame, fromBlocks_transpose, fromBlocks_multiply, hA, hB]
  have each (n : ℕ) (c : Bool) (hn : 0 < n) :
      Nonempty (RestoredPencil (bulkRowCount c n) (P n) (T c n) (U n) ρ) := by
    have hS := posterior_spherical_covariance_posSemidef (u n) (v n) ρ (hu n) (hv n) hρ.le
    cases c with
    | false =>
      let Z := fun i ω ↦ R n i ω - m n
      have hZ := (hi n).comp (fun _ x ↦ x - m n) (fun _ ↦ by fun_prop)
      exact restore (T false n) Z (fun _ ↦ rfl) _ _ ρ hρ hS hZ
        (fun i ↦ (gaussian_shift_to_zero (m n) _).fun_comp_hasLaw (hl n i))
        (A n) (B n) (hA n) (hB n) (ha n) (hb n)
    | true =>
      cases n with
      | zero => omega
      | succ k =>
        obtain ⟨O,hO⟩ := exists_centeringContrast k
        obtain ⟨hI,hL⟩ := hO.independent_gaussianContrastRows (R (k+1)) (m (k+1)) _ hS
          (hi (k+1)) (hl (k+1))
        let Z := fun (j : Fin k) ω ↦ toLp 2 ((Oᵀ*rowData (R (k+1)) ω) j)
        exact restore (T true (k+1)) Z (fun ω ↦ hO.scatter_eq (rowData (R (k+1)) ω)) _ _ ρ
          hρ hS hI hL (A _) (B _) (hA _) (hB _) (ha _) (hb _)
  classical
  let N (c : Bool) (n : ℕ) : Ω n → Matrix (Fin (bulkRowCount c n)) (K n) ℝ :=
    if hn : 0 < n then (each n c hn).some.noise else fun _ ↦ 0
  have hN (c : Bool) (n : ℕ) (hn : 0 < n) : N c n = (each n c hn).some.noise := dite_eq_left hn
  let D : PairedBulkRestoration P T ρ := {
    rotation := U
    orthogonal := hOrth
    noise := N
    restore := fun c n hn ↦ ⟨(each n c hn).some,(hN c n hn).symm⟩ }
  refine ⟨D,fun _ ↦ rfl,?_⟩
  intro c n ω
  by_cases hn : 0 < n
  · have h := (each n c hn).some.noise_bulkGram_eq ω
    change bulkGram n (N c n ω) = _
    rw [hN c n hn, h]
    rw [show fromCols (X c n ω) (Y c n ω) = _ from
      reducedBulk_analysisRows (R n) (m n) (A n) (B n) c ω]
    rfl
  · obtain rfl : n = 0 := by omega
    simp [bulkGram]

/-- Thus the weak law tested on the observed reduced data holds for the same
restoration used in the exterior trace limits, on the original probability space. -/
theorem gaussian_paired_restoration_with_aligned_weak_limit (x y : ℕ → ℝ)
    (μ : VectorMeasure ℝ Two) :
    let X := fun c n ↦ ccaAnalysisRows (reducedBulkXRow (R n) (m n) (A n) (B n)) 0 c
    let Y := fun c n ↦ ccaAnalysisRows (reducedBulkYRow (R n) (m n) (A n) (B n)) 0 c
    let S₀ := fun c n (ω : Ω n) ↦ bulkGram n (fromCols (X c n ω) (Y c n ω))
    (∀ c, HasRidgeMatrixWeakLimit P (S₀ c) x y μ) →
      ∃ D : PairedBulkRestoration P (fun c n ↦ ccaAnalysisRows (R n) (m n) c) ρ,
        ∀ c, HasRidgeMatrixWeakLimit P (fun n ω ↦ bulkGram n (D.noise c n ω)) x y μ := by
  intro X Y S₀ hweak
  obtain ⟨D,_,hD⟩ := gaussian_paired_restoration_aligned_grams P R m u v hu hv hρ hi hl A B hA hB ha hb
  exact ⟨D,fun c ↦ by simpa only [hD] using hweak c⟩

/-- The original-data local Schur estimates and the matrix weak law imply continuity
of the limiting negative resolvent integral from the exterior down to the edge. -/
theorem gaussian_aligned_weightedInverseIntegral_boundary (hp₁ : ∀ n, 0 < p n) {g : ℝ}
    (hg : 0 < g) (hp : Tendsto (fun n ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (x y : ℕ → ℝ) {x₀ y₀ e : ℝ} (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (μ : VectorMeasure ℝ Two) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hpos : ∀ D, MeasurableSet D → (μ D).PosSemidef)
    (htrace : ∀ D, MeasurableSet D → (μ D).trace = ν.real D) (hsupp : ∀ᵐ z ∂ν, z ≤ e) :
    let X := fun c n ↦ ccaAnalysisRows (reducedBulkXRow (R n) (m n) (A n) (B n)) 0 c
    let Y := fun c n ↦ ccaAnalysisRows (reducedBulkYRow (R n) (m n) (A n) (B n)) 0 c
    let S₀ := fun c n (ω : Ω n) ↦ bulkGram n (fromCols (X c n ω) (Y c n ω))
    HasBulkSchurEdgeEstimates P X Y x y hp₁ g x₀ e →
    (∀ c, HasRidgeMatrixWeakLimit P (S₀ c) x y μ) →
    ∀ {s : ℝ}, e ≤ s → Tendsto (fun t : ℝ ↦ -(∫ᵛ z, (t-z)⁻¹ ∂•μ)) (𝓝[>] s)
      (𝓝 (-(∫ᵛ z, (s-z)⁻¹ ∂•μ))) := by
  intro X Y S₀ hlocal hweak s hs
  obtain ⟨a,r,b,en,L,m₀,G,ha₀,hr,hb₀,hcenter,hG,hshape,hminus,hplus,hsqrt,hlaw⟩ := hlocal
  have hrows n := reducedBulkRows_gaussian (R n) (m n) (u n) (v n) (hu n) (hv n) ρ hρ
    (hi n) (hl n) (A n) (B n) (hA n) (hB n) (ha n) (hb n)
  have hscalar (c : Bool) := (hweak c).trace (ν := ν) (fun f ↦
    matrixTrace_integral_eq μ ν hpos htrace (f.integrable ν))
  have hedge := gaussian_limitingTrace_edgeMass_and_boundaryIntegral P
    (fun n ↦ reducedBulkXRow (R n) (m n) (A n) (B n))
    (fun n ↦ reducedBulkYRow (R n) (m n) (A n) (B n))
    (fun n ↦ (hrows n).1.1) (fun n ↦ (hrows n).1.2) hp₁ hg (bulk_aspect_of_full_aspect hg hp).1
    x y hx hy hx₀ hy₀ ha₀ en e hcenter (fun _ ↦ ν) L m₀ G hG hr hb₀
    hshape hminus hplus hsqrt hlaw hscalar false
  exact neg_weightedInverseIntegral_tendsto_from_right μ ν (matrixTrace_variation_le μ ν hpos htrace)
    hsupp hedge.1 hedge.2.1 hs

end Papers.arxiv_2612_50207.SphericalDesign
