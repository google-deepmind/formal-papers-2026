/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DeletedInverseBulkLimits
public import Papers.arxiv_2612_50207.DeletedInverseFrame
public import Papers.arxiv_2612_50207.DeletedInverseGeometry
public import Papers.arxiv_2612_50207.DeletedInverseWitness
import Mathlib.Tactic

/-! # Bounded inverse witnesses under the fixed-direction Gaussian experiment -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped Topology MatrixOrder Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- Every bounded inverse witness has both normalized traces near the two prescribed
limits, in outer probability, for either treatment of the mean. -/
theorem gaussian_deleted_inverse_witness_tendsto
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    {g k X Y : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g)) (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    (hX : X ∈ Ioo (0 : ℝ) 1) (hY : Y ∈ Ioo (0 : ℝ) 1) (he : oracleOverlapEquations g k (ρ^2) X Y)
    (c : Bool) (C ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ P n {ω | (fun i ↦ toLp 2 (ccaAnalysisRows (R n) (μ n) c ω i)) ∈
      posteriorTraceWitnessEvent n (p n) (q n) ρ C (1-X,1-Y) ε}) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := gaussian_deleted_inverse_bulk_limits hFSW P R μ u v hu hv hρ hρ₁ hi hl
  let d n (ω : Ω n) i := toLp 2 (ccaAnalysisRows (R n) (μ n) c ω i)
  let A n (ω : Ω n) := sphericalPosteriorSignalBlocks n (p n) (q n) ρ (d n ω) (B.rotation n)
  let κ n (ω : Ω n) := sphericalPosteriorLowEigenvalues n (p n) (q n) ρ (d n ω)
  obtain ⟨b,hb,m,_,h⟩ := hB hg hk hp hq hX hY he
  let good n := {ω | b • 1 ≤ (A n ω).toBlocks₂₂ ∧ m ≤ (κ n ω).2}
  let bulk n (ω : Ω n) := posteriorBulkTracePair n (A n ω).toBlocks₂₂
  let W t n := {ω | d n ω ∈ posteriorTraceWitnessEvent n (p n) (q n) ρ C (1-X,1-Y) t}
  apply deletedInverse_witness_tail_of_comparison P good bulk (1-X,1-Y) W
    (6*(C+b⁻¹)) (h c).1 (h c).2.2 _ ε hε
  intro n hn ω hgood t hwit
  obtain ⟨G,w,hG,_,_,hGK,ht⟩ := hwit
  obtain ⟨H,_⟩ := B.restore c n hn
  obtain ⟨X₀,Y₀,hx,hy,hframe⟩ := H.rotation_frame ω (B.orthogonal n)
  have hf := hgood.1
  change b • 1 ≤ (sphericalPosteriorSignalBlocks n (p n) (q n) ρ (d n ω) (B.rotation n)).toBlocks₂₂ at hf
  rw [hframe] at hf
  apply ht.trans
  apply (dist_triangle (posteriorMarginalTracePair n G) (bulk n ω) (1-X,1-Y)).trans
  apply add_le_add _ le_rfl
  change dist _ (posteriorBulkTracePair n
    (sphericalPosteriorSignalBlocks n (p n) (q n) ρ (d n ω) (B.rotation n)).toBlocks₂₂) ≤ _
  rw [hframe]
  exact deletedInverse_geometry n (p n) (q n) ρ (d n ω) X₀ Y₀ hx hy G w hG hGK hb hf

end Papers.arxiv_2612_50207.SphericalDesign
