/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.AlignedExteriorSchur
public import Papers.arxiv_2612_50207.CompactEmpiricalSchur
public import Papers.arxiv_2612_50207.CompactWeakGapSchur
public import Papers.arxiv_2612_50207.EmpiricalSchurOrder
public import Papers.arxiv_2612_50207.TwoSchurOrderNorm
import Mathlib.Tactic

/-! # The empirical signal Schur complement at a fixed distance above the noise edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology MatrixOrder Matrix.Norms.L2Operator
variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "X" n => Fin (p n + 1)
local notation "Y" n => Fin (q n + 1)
local notation "J" n => Fin (p n + 1) ⊕ Fin (q n + 1)
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- On any compact set of positive penalties, the empirical Schur complement at
the noise edge plus a fixed positive offset converges uniformly in operator norm
and all bulk blocks are positive definite with probability tending to one.
For small fixed offsets, the sample matrix also satisfies a uniform lower bound
of order √δ wherever the full limiting root lies at most δ/2 above the edge.
The same frames and probability bounds cover both centering conventions. -/
theorem gaussian_paired_schur_at_edge_add_of_fanSunWang
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (X n)) (v : ∀ n, EuclideanSpace ℝ (Y n))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n+1 : ℕ) : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1 : ℕ) : ℝ)/n) atTop (𝓝 k)) :
    ∃ (A : ∀ n, Matrix (X n) (X n) ℝ) (B : ∀ n, Matrix (Y n) (Y n) ℝ),
      (∀ n, (A n)ᵀ * A n = 1) ∧ (∀ n, (B n)ᵀ * B n = 1) ∧
      (∀ n, (A n)ᵀ *ᵥ u n = Pi.single 0 1) ∧ (∀ n, (B n)ᵀ *ᵥ v n = Pi.single 0 1) ∧
      ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ioi 0 ×ˢ Ioi 0 →
      let edge := fun z ↦ (candidateEdgeValues g k z).1
      let H := fun δ c n (ω : Ω n) (z : ℝ × ℝ) ↦ empiricalShiftedBlocks
        (ccaAnalysisRows (R n) (μ n) c ω) z.1 z.2 (edge z + δ) (frame (A n) (B n)) (order (p n) (q n))
      let M := fun δ (z : ℝ × ℝ) ↦ outlierSignalSchur g k z.1 z.2 ρ (edge z + δ)
      (∀ δ > 0, ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
        (¬(H δ c n ω z).toBlocks₂₂.PosDef ∨ ε ≤ ‖signalSchurComplement (H δ c n ω z) - M δ z‖)})
          atTop (𝓝 0)) ∧
      ∃ b > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
        fullRootLimit g k ρ z - edge z ≤ δ/2 ∧
        ¬ ((b * √δ) • (1 : Two) ≤ signalSchurComplement (H δ c n ω z))}) atTop (𝓝 0) := by
  obtain ⟨A,B,hA,hB,ha,hb,extLim⟩ :=
    gaussian_paired_aligned_exterior_schur_of_fanSunWang hFSW P R μ u v hu hv hρ hi hl
  refine ⟨A,B,hA,hB,ha,hb,?_⟩
  intro K hK hpos edge H M
  have reduced {d : ℕ → ℕ} {l : ℝ} (hd : Tendsto (fun n ↦ ((d n+1 : ℕ) : ℝ)/n) atTop (𝓝 l)) :
      Tendsto (fun n ↦ (d n : ℝ)/n) atTop (𝓝 l) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_div,add_sub_cancel_right,sub_zero] using
      hd.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have uniform (δ : ℝ) (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
        (¬(H δ c n ω z).toBlocks₂₂.PosDef ∨ ε ≤ ‖signalSchurComplement (H δ c n ω z) - M δ z‖)})
        atTop (𝓝 0) := by
    let graph := fun z : ℝ × ℝ ↦ (z,edge z+δ)
    have cont : ContinuousOn graph K := by
      intro z hz
      have ce : ContinuousAt edge z := (candidateEdgeValues_analyticOnNhd hg hk z (hpos hz)).continuousAt.fst
      exact (continuousAt_id.prodMk (ce.add continuousAt_const)).continuousWithinAt
    have domain : ∀ a ∈ graph '' K, 0 < a.1.1 ∧ 0 < a.1.2 ∧ (candidateEdgeValues g k a.1).1 < a.2 := by
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨(hpos hz).1,(hpos hz).2,lt_add_of_pos_right _ hδ⟩
    have h := compact_empirical_schur_of_pointwise P (fun c n ↦ ccaAnalysisRows (R n) (μ n) c)
      (fun n ↦ frame (A n) (B n)) (fun n ↦ order (p n) (q n)) (ρ := ρ) hg hk
      (fun a hx hy ht c ↦ extLim hg hk hx hy (reduced hp) (reduced hq) a.2 ht c)
      (hK.image_of_continuousOn cont) domain hε
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    intro n
    exact measure_mono fun ω ⟨c,z,hz,hbad⟩ ↦ ⟨c,graph z,⟨z,hz,rfl⟩,hbad⟩
  refine ⟨uniform,?_⟩
  obtain ⟨c,hc,δ₀,hδ₀,lower⟩ := compact_weak_gap_schur_lower_bound hg hk hρ hK hpos
  refine ⟨c/2,half_pos hc,δ₀,hδ₀,?_⟩
  intro δ hδ
  let r := c/2 * √δ
  have hr : 0 < r := mul_pos (half_pos hc) (Real.sqrt_pos.mpr hδ.1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (uniform δ hδ.1 r hr) (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  rintro ω ⟨i,z,hz,hgap,hbad⟩
  refine ⟨i,z,hz,Or.inr (le_of_not_gt ?_)⟩
  intro hsmall
  apply hbad
  have perturb := two_sub_smul_one_le_of_norm
    (empiricalSignalSchur_isHermitian (ccaAnalysisRows (R n) (μ n) i ω) (frame (A n) (B n))
      (order (p n) (q n)) z.1 z.2 (edge z+δ))
    (outlierSignalSchur_isHermitian g k z.1 z.2 ρ (edge z+δ)) hsmall.le
  calc
    (c/2*√δ) • (1 : Two) = (c*√δ) • (1 : Two) - r • (1 : Two) := by
      rw [← sub_smul]
      congr 1
      dsimp only [r]
      ring
    _ ≤ M δ z - r • (1 : Two) := sub_le_sub_right (lower z hz δ hδ hgap) _
    _ ≤ _ := perturb

end Papers.arxiv_2612_50207.SphericalDesign
