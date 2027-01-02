/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianSchurIncrement
public import Papers.arxiv_2612_50207.FixedOffsetConfinement
public import Papers.arxiv_2612_50207.LocalPencilCount
import Mathlib.Tactic

/-! # The Gaussian local pencil count and center in Proposition C.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix SphericalDesign MeasureTheory ProbabilityTheory Filter Set
open scoped MatrixOrder Topology

/-- For either centering convention, Gaussian first-view rows supply the increment
event. The two fixed-offset marginal estimates supply confinement; the averaged
local law and square-root bound supply the dyadic count with the same center. -/
theorem gaussian_localPencilCount_highProbability
    {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (p n))) (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 1) (P n)) (c : Bool)
    (Y : ∀ n, Ω n → Matrix (Fin n) (Fin (q n)) ℝ) (hp : ∀ n, 0 < p n)
    {γ x₀ y₀ a : ℝ} (hγ : 0 < γ) (hγn : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 γ))
    (x y : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (ha : 0 < a)
    (e : ∀ n, Ω n → ℝ) (L : ∀ n, Ω n → ℝ → ℝ) (m₀ : ∀ n, Ω n → ℝ → ℂ)
    (G : ∀ n, Set (Ω n)) (hG : Tendsto (fun n ↦ (P n).real (G n)ᶜ) atTop (𝓝 0))
    {η : ℕ → ℝ} {R₀ A ε : ℝ} (hη : ∀ n, 0 < η n) (hR₀ : ∀ n, η n ≤ R₀)
    (hA : 0 ≤ A) (hε : 0 < ε) :
    let d := fun n : ℕ ↦ (n:ℝ)^(-(2/3:ℝ))
    let C := x₀+1 + (1+(a^2)⁻¹)*(gaussianDesignBound (γ+1) 1)^2
    let X := fun n (ω : Ω n) ↦ ccaAnalysisRows (R n) 0 c ω
    let err := fun n ω t ↦ signedSampleSchurMinEigenvalue n (X n ω) (Y n ω) (x n) (y n) (hp n) t
      - L n ω t
    Tendsto (fun n ↦ d n/η n) atTop (𝓝 0) →
    (∀ᶠ n in atTop, ∀ ω ∈ G n,
      a+R₀ ≤ e n ω ∧ L n ω (e n ω-d n) ≤ 0 ∧ 0 ≤ L n ω (e n ω+d n)) →
    IsBoundedInProbabilityAtRate P (fun n ↦ (G n).indicator (fun ω ↦ err n ω (e n ω-d n))) d →
    IsBoundedInProbabilityAtRate P (fun n ↦ (G n).indicator (fun ω ↦ err n ω (e n ω+d n))) d →
    (∀ᶠ n : ℕ in atTop, ∀ ω ∈ G n, ∀ w : ℝ, d n ≤ w → w ≤ C*R₀ →
      (m₀ n ω w).im ≤ A*Real.sqrt w) →
    HasAveragedLocalLawOn P G
      (fun n ω w ↦ signedSampleSchurNormalizedTrace n (X n ω) (Y n ω) (x n) (y n) (e n ω) w)
      m₀ (1/3) (C*R₀) →
    let dim := fun n : ℕ ↦ (show 0 < Fintype.card (Fin (p n) ⊕ Fin (q n)) by
      have := hp n
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega)
    let roots := fun n (ω : Ω n) i ↦ selectedRidgeRoot (x n) (y n) i
      (bulkGram n (fromCols (X n ω) (Y n ω)))
    let grid := fun n ↦ EdgeRadiusGrid.dyadic (hη n) (hR₀ n)
    let K := 2*(γ+1)*A*C*Real.sqrt C
    let good := fun n ↦ {ω : Ω n | |roots n ω ⟨0,dim n⟩ - e n ω| ≤ η n ∧
      ∀ j : Fin ((grid n).steps+1), let r := (grid n).radius j
        ((Finset.univ.filter fun i ↦ |roots n ω i - e n ω| ≤ r).card : ℝ) ≤
          K*n*(r*Real.sqrt r)+(n:ℝ)^ε}
    let localCount := fun n ↦ {ω : Ω n | HasLocalEdgeCount n (roots n ω) (roots n ω ⟨0,dim n⟩)
      (η n) R₀ 2 K ((n:ℝ)^ε)}
    Tendsto (fun n ↦ (P n).real (good n)ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (P n).real (good n)) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (P n).real (localCount n)ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (P n).real (localCount n)) atTop (𝓝 1) := by
  intro d C X err hband hshape hminus hplus hsqrt hlaw dim roots grid K good localCount
  have hC : 0 < C := by dsimp only [C]; positivity
  have hR₀pos : 0 < R₀ := (hη 0).trans_le (hR₀ 0)
  have hpen : ∀ᶠ n in atTop, 0 < x n ∧ 0 < y n :=
    (hx.eventually_const_lt hx₀).and (hy.eventually_const_lt hy₀)
  have hfloor : ∀ᶠ n in atTop, x₀/2 ≤ x n ∧ 0 < y n :=
    ((hx.eventually_const_lt (half_lt_self hx₀)).mono fun _ h ↦ h.le).and
      (hy.eventually_const_lt hy₀)
  have hconf : IsBoundedInProbabilityAtRate P (fun n ω ↦ roots n ω ⟨0,dim n⟩-e n ω) d := by
    apply signedSampleSchur_leadingRoot_confinement_fixed_offsets P X Y hp x y (half_pos hx₀)
      hfloor e L G hG (add_pos ha hR₀pos) hshape hminus hplus
  have hwindow : ∀ᶠ n in atTop, ∀ ω ∈ G n, a ≤ e n ω-R₀ := by
    filter_upwards [hshape] with n hs
    intro ω hω
    linarith only [(hs ω hω).1]
  have hdim : ∀ᶠ n in atTop, 0 < p n ∧ (p n : ℝ) ≤ (γ+1)*n := by
    filter_upwards [hγn.eventually_lt_const (lt_add_one γ), eventually_gt_atTop (0:ℕ)] with n h hn
    exact ⟨hp n, (div_le_iff₀ (Nat.cast_pos.mpr hn : 0 < (n:ℝ))).mp h.le⟩
  have hscale : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-1+(1/3:ℝ)) ≤ C*η n := by
    filter_upwards [hband.eventually_lt_const hC] with n h
    rw [show -1+(1/3:ℝ) = -(2/3:ℝ) by norm_num]
    exact (div_le_iff₀ (hη n)).mp h.le
  have hsqrt' : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ G n, ∀ w : ℝ, (n:ℝ)^(-1+(1/3:ℝ)) ≤ w → w ≤ C*R₀ →
      (m₀ n ω w).im ≤ A*Real.sqrt w := by
    rw [show -1+(1/3:ℝ) = -(2/3:ℝ) by norm_num]
    exact hsqrt
  have full := gaussian_signedSampleSchur_increment_uniform (q := q) P R hi hl hγ ha hγn
    x y hx hy hy₀
  have hinc : Tendsto (fun n ↦ (P n).real {ω : Ω n | ∀ u v : ℝ, a ≤ u → u ≤ v →
      let H := signedSampleSchur n (X n ω) (Y n ω) (x n) (y n)
      (x n*(v-u)) • 1 ≤ H v - H u ∧ H v - H u ≤ (C*(v-u)) • 1}ᶜ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
      (.of_forall fun _ ↦ measureReal_nonneg)
    filter_upwards [full.2.1] with n h
    apply (measureReal_mono (μ := P n) (compl_subset_compl.mpr ?_)).trans h
    intro ω hω u v hu huv
    exact hω c (Y n ω) u v hu huv
  exact signedSampleSchur_localPencilCount_highProbability P X Y x y e m₀ G hG dim hpen ha hC
    hη hR₀ hband hwindow hinc hconf (by norm_num : 0 < (1/3:ℝ)) hA (by positivity : 0 ≤ γ+1)
    hscale hdim hsqrt' hlaw hε

end Papers.arxiv_2612_50207
