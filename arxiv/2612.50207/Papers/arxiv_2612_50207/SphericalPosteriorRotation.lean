/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalAnalysisSample
public import Papers.arxiv_2612_50207.GaussianExpectedOracleRegret
public import Papers.arxiv_2612_50207.SchurOrthogonalCoordinates
public import Papers.arxiv_2612_50207.SphericalRestoredPencil
import Mathlib.Tactic

/-! # Rotational invariance of the two smallest posterior eigenvalues -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix MeasureTheory ProbabilityTheory WithLp
open SphericalDesign
variable {n p q : ℕ}
local notation "X" => Fin (p+1)
local notation "Y" => Fin (q+1)
local notation "I" => X ⊕ Y
local notation "D" => SphericalSample n p q

private theorem oracle_frame (S : Matrix I I ℝ) (x y ρ : ℝ)
    (A : Matrix X X ℝ) (B : Matrix Y Y ℝ) (hA : Aᵀ*A = 1) (hB : Bᵀ*B = 1) :
    let U := frame A B
    posteriorOracleMatrix (Uᵀ * S * U) x y ρ = Uᵀ * posteriorOracleMatrix S x y ρ * U := by
  intro U
  have hd : diagonal (Sum.elim (fun _ : X ↦ x) (fun _ : Y ↦ y)) =
      fromBlocks (x • (1 : Matrix X X ℝ)) 0 0 (y • (1 : Matrix Y Y ℝ)) := by
    ext (i|i) (j|j) <;> simp [diagonal_apply, Matrix.one_apply]
  obtain ⟨P,Q,R,T,rfl⟩ : ∃ P Q R T, S = fromBlocks P Q R T :=
    ⟨_, _, _, _, (fromBlocks_toBlocks S).symm⟩
  simp [posteriorOracleMatrix, hd, U, frame, fromBlocks_transpose, fromBlocks_multiply,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hA, hB]

private theorem ordered_rotation (K K' U : Matrix I I ℝ) (hK : K.IsHermitian)
    (hK' : K'.IsHermitian) (hU : Uᵀ * U = 1) (eqn : K' = Uᵀ*K*U)
    (j : Fin (Fintype.card I)) : hK'.eigenvalues₀ j = hK.eigenvalues₀ j := by
  subst K'
  exact eigenvalues₀_orthogonalCoordinates K U hK hU (Equiv.refl _) j j rfl

/-- Within-view rotations preserve both lowest posterior eigenvalues for the same
sample, whether we use the known mean or subtract the sample mean. -/
theorem sphericalPosteriorLowEigenvalues_rotate (ρ : ℝ) (A : Matrix X X ℝ)
    (B : Matrix Y Y ℝ) (hA : Aᵀ*A = 1) (hB : Bᵀ*B = 1) (d : D) (c : Bool) :
    let U := frame A B
    let L := toEuclideanCLM (𝕜 := ℝ) Uᵀ
    sphericalPosteriorLowEigenvalues n p q ρ (sphericalAnalysisSample c (fun i ↦ L (d i))) =
      sphericalPosteriorLowEigenvalues n p q ρ (sphericalAnalysisSample c d) := by
  intro U L
  let Z : Matrix (Fin n) I ℝ := fun i ↦ (sphericalAnalysisSample c d i).ofLp
  let V : Matrix (Fin n) I ℝ := fun i ↦ (sphericalAnalysisSample c (fun i ↦ L (d i)) i).ofLp
  have hrot : rowData (fun i (z : D) ↦ L (z i)) d = rowData (fun i (z : D) ↦ z i) d * U :=
    rowData_transpose U (fun i (z : D) ↦ z i) d
  have hV : V = Z * U := by
    cases c with
    | false =>
      simp only [V, Z, sphericalAnalysisSample_false]
      ext i j
      exact congrFun (mulVec_transpose U (d i).ofLp) j
    | true =>
      change sampleCenter n * rowData (fun i (z : D) ↦ L (z i)) d =
        (sampleCenter n * rowData (fun i (z : D) ↦ z i) d) * U
      rw [hrot, Matrix.mul_assoc]
  have hg : empiricalGram V = Uᵀ * empiricalGram Z * U := by
    rw [hV]
    simp only [empiricalGram, transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  let x := ((p+1 : ℕ) : ℝ) / n
  let y := ((q+1 : ℕ) : ℝ) / n
  have hK : posteriorOracleMatrix (empiricalGram V) x y ρ =
      Uᵀ * posteriorOracleMatrix (empiricalGram Z) x y ρ * U := by
    rw [hg]
    exact oracle_frame (empiricalGram Z) x y ρ A B hA hB
  have hU : Uᵀ * U = 1 := by
    simp [U, frame, fromBlocks_transpose, fromBlocks_multiply, hA, hB]
  have he := ordered_rotation _ _ U
    (posteriorOracleMatrix_isHermitian _ (empiricalGram_posSemidef Z).isHermitian x y ρ)
    (posteriorOracleMatrix_isHermitian _ (empiricalGram_posSemidef V).isHermitian x y ρ) hU hK
  exact Prod.ext (he _) (he _)

/-- Conditional on any two unit directions, every event determined by the pair of
low eigenvalues for both centering conventions has the same probability. -/
theorem sphericalSamplingKernel_lowEigenvalues_event_eq (n p q : ℕ) (ρ : ℝ) (hρ : |ρ| < 1)
    (θ θ' : SphericalParameters p q) (E : Set (SphericalSample n p q)) (hE : MeasurableSet E)
    (hinv : ∀ d z : SphericalSample n p q,
      (∀ c : Bool, sphericalPosteriorLowEigenvalues n p q ρ (sphericalAnalysisSample c d) =
        sphericalPosteriorLowEigenvalues n p q ρ (sphericalAnalysisSample c z)) →
        (d ∈ E ↔ z ∈ E)) :
    sphericalSamplingKernel n p q ρ θ E = sphericalSamplingKernel n p q ρ θ' E := by
  let covRef := SphericalDesign.covariance ρ
    (Pi.single (0 : Fin (p+1)) 1) (Pi.single (0 : Fin (q+1)) 1)
  let P := Measure.pi (fun _ : Fin n ↦ multivariateGaussian 0 covRef)
  have common (a : SphericalParameters p q) : sphericalSamplingKernel n p q ρ a E = P E := by
    have hx : ‖a.1.val‖ = 1 := by simp
    have hy : ‖a.2.val‖ = 1 := by simp
    obtain ⟨A,hA,hu⟩ := exists_frame _ hx
    obtain ⟨B,hB,hv⟩ := exists_frame _ hy
    let U := frame A B
    let L := toEuclideanCLM (𝕜 := ℝ) Uᵀ
    let covA := SphericalDesign.covariance ρ a.1.val a.2.val
    have hcov := posterior_spherical_covariance_posSemidef a.1.val a.2.val ρ hx hy hρ.le
    have hc : Uᵀ * covA * U = covRef :=
      covariance_rotated _ _ ρ A B hA hB hu hv
    have hl : MeasurePreserving L (multivariateGaussian 0 covA) (multivariateGaussian 0 covRef) := by
      simpa only [map_zero, hc, L] using measurePreserving_gaussian_transpose U 0 covA hcov
    have hp : MeasurePreserving (fun (d : SphericalSample n p q) i ↦ L (d i))
        (sphericalSamplingKernel n p q ρ a) P :=
      measurePreserving_pi _ _ (fun _ : Fin n ↦ hl)
    have he : (fun (d : SphericalSample n p q) i ↦ L (d i)) ⁻¹' E = E :=
      Set.ext fun d ↦ hinv _ _ (sphericalPosteriorLowEigenvalues_rotate ρ A B hA hB d)
    simpa only [he] using hp.measure_preimage hE.nullMeasurableSet
  exact (common θ).trans (common θ').symm

end Papers.arxiv_2612_50207
