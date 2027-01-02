/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DyadicSchurCount
public import Papers.arxiv_2612_50207.EdgeConfinementRate
public import Papers.arxiv_2612_50207.SignedSchurRootCount
import Mathlib.Tactic

/-! # The local pencil count at the sample-dependent edge in Proposition C.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter Matrix MeasureTheory Set SphericalDesign
open scoped MatrixOrder Topology

/-- A vanishing failure probability implies that the success probability tends to one,
including for events described by a supremum over a continuum. -/
theorem probReal_tendsto_one_of_failure {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (E : ∀ n, Set (Ω n))
    (h : Tendsto (fun n ↦ (P n).real (E n)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real (E n)) atTop (𝓝 1) := by
  have hlo := (tendsto_const_nhds (x := (1:ℝ))).sub h
  rw [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds _ (fun _ ↦ measureReal_le_one)
  intro n
  have cover := measureReal_union_le (μ := P n) (E n) (E n)ᶜ
  rw [union_compl_self, probReal_univ] at cover
  change 1 - _ ≤ (P n).real (E n)
  linarith only [cover]

/-- With probability tending to one, the actual edge center confines the leading root and
all windows on its dyadic grid satisfy the pencil count of Lemma C.1. The Schur count and
the pencil count use the same constant and additive error. Both failure probabilities are
recorded so that the result can be intersected with other events without measurability
assumptions on the choice of the center. -/
theorem signedSampleSchur_localPencilCount_highProbability
    {p q r : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Ω n → Matrix (Fin (r n)) (Fin (p n)) ℝ)
    (Y : ∀ n, Ω n → Matrix (Fin (r n)) (Fin (q n)) ℝ)
    (x y : ℕ → ℝ) (e : ∀ n, Ω n → ℝ) (m₀ : ∀ n, Ω n → ℝ → ℂ)
    (G : ∀ n, Set (Ω n)) (hG : Tendsto (fun n ↦ (P n).real (G n)ᶜ) atTop (𝓝 0))
    (dim : ∀ n, 0 < Fintype.card (Fin (p n) ⊕ Fin (q n)))
    (hpen : ∀ᶠ n in atTop, 0 < x n ∧ 0 < y n)
    {a C R₀ : ℝ} {η : ℕ → ℝ} (ha : 0 < a) (hC : 0 < C)
    (hη : ∀ n, 0 < η n) (hR₀ : ∀ n, η n ≤ R₀)
    (hband : Tendsto (fun n : ℕ ↦ (n:ℝ)^(-(2/3:ℝ)) / η n) atTop (𝓝 0))
    (hwindow : ∀ᶠ n in atTop, ∀ ω ∈ G n, a ≤ e n ω-R₀)
    (hinc : Tendsto (fun n ↦ (P n).real {ω | ∀ u v : ℝ, a ≤ u → u ≤ v →
      let H := signedSampleSchur n (X n ω) (Y n ω) (x n) (y n)
      (x n*(v-u)) • 1 ≤ H v-H u ∧ H v-H u ≤ (C*(v-u)) • 1}ᶜ) atTop (𝓝 0))
    (hconf : IsBoundedInProbabilityAtRate P (fun n ω ↦ selectedRidgeRoot (x n) (y n)
      ⟨0,dim n⟩ (bulkGram n (fromCols (X n ω) (Y n ω))) - e n ω)
        (fun n : ℕ ↦ (n:ℝ)^(-(2/3:ℝ))))
    {α A Γ : ℝ} (hα : 0 < α) (hA : 0 ≤ A) (hΓ : 0 ≤ Γ)
    (hscale : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-1+α) ≤ C*η n)
    (hdim : ∀ᶠ n in atTop, 0 < p n ∧ (p n : ℝ) ≤ Γ*n)
    (hsqrt : ∀ᶠ n in atTop, ∀ ω ∈ G n, ∀ w : ℝ, (n:ℝ)^(-1+α) ≤ w → w ≤ C*R₀ →
      (m₀ n ω w).im ≤ A*Real.sqrt w)
    (hlaw : HasAveragedLocalLawOn P G (fun n ω w ↦
      signedSampleSchurNormalizedTrace n (X n ω) (Y n ω) (x n) (y n) (e n ω) w) m₀ α (C*R₀))
    {ε : ℝ} (hε : 0 < ε) :
    let roots := fun n (ω : Ω n) i ↦ selectedRidgeRoot (x n) (y n) i
      (bulkGram n (fromCols (X n ω) (Y n ω)))
    let grid := fun n ↦ EdgeRadiusGrid.dyadic (hη n) (hR₀ n)
    let K := 2*Γ*A*C*Real.sqrt C
    let good := fun n ↦ {ω : Ω n | |roots n ω ⟨0,dim n⟩ - e n ω| ≤ η n ∧
      ∀ j : Fin ((grid n).steps+1), let R := (grid n).radius j
        ((Finset.univ.filter fun i ↦ |roots n ω i - e n ω| ≤ R).card : ℝ) ≤
          K*n*(R*Real.sqrt R) + (n:ℝ)^ε}
    let localCount := fun n ↦ {ω : Ω n | HasLocalEdgeCount n (roots n ω) (roots n ω ⟨0,dim n⟩)
      (η n) R₀ 2 K ((n:ℝ)^ε)}
    Tendsto (fun n ↦ (P n).real (good n)ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (P n).real (good n)) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (P n).real (localCount n)ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (P n).real (localCount n)) atTop (𝓝 1) := by
  intro roots grid K good localCount
  let inc := fun n ↦ {ω : Ω n | ∀ u v : ℝ, a ≤ u → u ≤ v →
    let H := signedSampleSchur n (X n ω) (Y n ω) (x n) (y n)
    (x n*(v-u)) • 1 ≤ H v-H u ∧ H v-H u ≤ (C*(v-u)) • 1}
  let far := fun n ↦ {ω : Ω n | η n < |roots n ω ⟨0,dim n⟩ - e n ω|}
  let schur := fun n ↦ {ω : Ω n | ∀ j : Fin ((grid n).steps+1), let R := (grid n).radius j
    ((Finset.univ.filter fun i ↦
      |signedSampleSchurEigenvalue n (X n ω) (Y n ω) (x n) (y n) (e n ω) i| ≤ C*R).card : ℝ) ≤
        K*n*(R*Real.sqrt R) + (n:ℝ)^ε}
  change Tendsto (fun n ↦ (P n).real (inc n)ᶜ) atTop (𝓝 0) at hinc
  have hfar : Tendsto (fun n ↦ (P n).real (far n)) atTop (𝓝 0) :=
    (hconf.bandwidth (.of_forall hη) hband).1
  have hschur : Tendsto (fun n ↦ (P n).real (schur n)ᶜ) atTop (𝓝 0) :=
    (signedSampleSchur_dyadic_count_highProbability P X Y x y e m₀ G hG hη hR₀ hα hC hA hΓ
      hscale hdim hsqrt hlaw hε).2.1
  have hfail : Tendsto (fun n ↦ (P n).real (good n)ᶜ) atTop (𝓝 0) := by
    have hsum := ((hG.add hinc).add hfar).add hschur
    simp only [add_zero] at hsum
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_gt_atTop (0:ℕ), hpen, hwindow] with n hn hxy hwin
    have cover : (good n)ᶜ ⊆ (((G n)ᶜ ∪ (inc n)ᶜ) ∪ far n) ∪ (schur n)ᶜ := by
      intro ω hω
      by_contra outside
      have hg : ω ∈ G n := by simpa using fun h ↦ outside (Or.inl (Or.inl (Or.inl h)))
      have hi : ω ∈ inc n := by simpa using fun h ↦ outside (Or.inl (Or.inl (Or.inr h)))
      have near : |roots n ω ⟨0,dim n⟩ - e n ω| ≤ η n :=
        le_of_not_gt fun h ↦ outside (Or.inl (Or.inr h))
      have hc : ω ∈ schur n := by simpa using fun h ↦ outside (Or.inr h)
      apply hω
      refine ⟨near, fun j ↦ ?_⟩
      obtain ⟨lo, hiR⟩ := (grid n).radius_bounds j
      have cmp := signedSampleSchur_rootCount_le n (X n ω) (Y n ω) hn hxy.1 hxy.2 ha hC.le hi
        ((hη n).le.trans lo) (le_trans (hwin ω hg) (sub_le_sub_left hiR _))
      exact (Nat.cast_le.mpr cmp).trans (hc j)
    exact (measureReal_mono (μ := P n) cover).trans ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl))
  have sub (n : ℕ) : good n ⊆ localCount n :=
    fun ω h ↦ ⟨e n ω, grid n, h.1, h.2⟩
  have hlocal : Tendsto (fun n ↦ (P n).real (localCount n)ᶜ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfail
      (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono (compl_subset_compl.mpr (sub n)))
  exact ⟨hfail, probReal_tendsto_one_of_failure P good hfail, hlocal,
    probReal_tendsto_one_of_failure P localCount hlocal⟩

end Papers.arxiv_2612_50207
