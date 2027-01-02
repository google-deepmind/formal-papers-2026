/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.EdgeDyadicGrid
public import Papers.arxiv_2612_50207.FiniteGridLocalLaw
public import Papers.arxiv_2612_50207.SchurLocalLawCount
import Mathlib.Tactic

/-! # The Schur eigenvalue count on the dyadic grid in Proposition C.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory Filter Set
open scoped Topology

/-- The averaged local law at positive imaginary arguments on a typical event.
The cutoff in n is uniform in the deterministic width w. Each probability here
concerns only one width; the comparison trace may depend on the sample. -/
def HasAveragedLocalLawOn {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (G : ∀ n, Set (Ω n)) (m m₀ : ∀ n, Ω n → ℝ → ℂ) (a W : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, ∀ w : ℝ,
    (n:ℝ)^(-1+a) ≤ w → w ≤ W →
      (P n).real (G n ∩ {ω | (n:ℝ)^δ / ((n:ℝ)*w) < ‖m n ω w - m₀ n ω w‖}) ≤ (n:ℝ)^(-D)

/-- Given the averaged local law and the square-root bound, the Schur count holds
at every dyadic grid radius with probability tending to one. The last radius is R₀
and the additive error has coefficient one. -/
theorem signedSampleSchur_dyadic_count_highProbability
    {p q r : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Ω n → Matrix (Fin (r n)) (Fin (p n)) ℝ)
    (Y : ∀ n, Ω n → Matrix (Fin (r n)) (Fin (q n)) ℝ)
    (x y : ℕ → ℝ) (e : ∀ n, Ω n → ℝ) (m₀ : ∀ n, Ω n → ℝ → ℂ)
    (G : ∀ n, Set (Ω n)) (hG : Tendsto (fun n ↦ (P n).real (G n)ᶜ) atTop (𝓝 0))
    {η : ℕ → ℝ} {R₀ a C A Γ : ℝ} (hη : ∀ n, 0 < η n) (hR₀ : ∀ n, η n ≤ R₀)
    (ha : 0 < a) (hC : 0 < C) (hA : 0 ≤ A) (hΓ : 0 ≤ Γ)
    (hscale : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-1+a) ≤ C*η n)
    (hdim : ∀ᶠ n in atTop, 0 < p n ∧ (p n : ℝ) ≤ Γ*n)
    (hsqrt : ∀ᶠ n in atTop, ∀ ω ∈ G n, ∀ w : ℝ, (n:ℝ)^(-1+a) ≤ w → w ≤ C*R₀ →
      (m₀ n ω w).im ≤ A*Real.sqrt w)
    (hlaw : HasAveragedLocalLawOn P G
      (fun n ω w ↦ signedSampleSchurNormalizedTrace n (X n ω) (Y n ω) (x n) (y n) (e n ω) w)
      m₀ a (C*R₀)) {ε : ℝ} (hε : 0 < ε) :
    let grid := fun n ↦ EdgeRadiusGrid.dyadic (hη n) (hR₀ n)
    let K := 2*Γ*A*C*Real.sqrt C
    let good := fun n ↦ {ω : Ω n | ∀ j : Fin ((grid n).steps + 1),
      let R := (grid n).radius j
      ((Finset.univ.filter (fun i ↦
        |signedSampleSchurEigenvalue n (X n ω) (Y n ω) (x n) (y n) (e n ω) i| ≤ C*R)).card : ℝ) ≤
          K*n*(R*Real.sqrt R) + (n:ℝ)^ε}
    (∀ᶠ n in atTop, (P n).real (good n)ᶜ ≤
      (P n).real (G n)ᶜ + (((grid n).steps+1 : ℕ) : ℝ)*(n:ℝ)^(-3:ℝ)) ∧
      Tendsto (fun n ↦ (P n).real (good n)ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (P n).real (good n)) atTop (𝓝 1) := by
  intro grid K good
  let J := fun n ↦ Fin ((grid n).steps+1)
  let width := fun n (j : J n) ↦ C*(grid n).radius j
  let m := fun n (ω : Ω n) w ↦ signedSampleSchurNormalizedTrace n (X n ω) (Y n ω)
    (x n) (y n) (e n ω) w
  let bad := fun n (j : J n) ↦ G n ∩ {ω : Ω n |
    (n:ℝ)^(ε/2) / ((n:ℝ)*width n j) < ‖m n ω (width n j) - m₀ n ω (width n j)‖}
  have domain (n : ℕ) (hs : (n:ℝ)^(-1+a) ≤ C*η n) (j : J n) :
      (n:ℝ)^(-1+a) ≤ width n j ∧ width n j ≤ C*R₀ := by
    obtain ⟨lo, hi⟩ := (grid n).radius_bounds j
    exact ⟨hs.trans (mul_le_mul_of_nonneg_left lo hC.le), mul_le_mul_of_nonneg_left hi hC.le⟩
  have card : ∀ᶠ n in atTop, Fintype.card (J n) ≤ n+1 := by
    filter_upwards [EdgeRadiusGrid.dyadic_card_le_eventually hη hR₀ hC ha hscale] with n hn
    simpa only [J, grid, Fintype.card_fin] using hn.trans (Nat.le_succ n)
  have tail : ∀ᶠ n in atTop, ∀ j : J n, (P n).real (bad n j) ≤ (n:ℝ)^(-3:ℝ) := by
    filter_upwards [hlaw (ε/2) (half_pos hε) 3 (by norm_num), hscale] with n hl hs
    intro j
    exact hl (width n j) (domain n hs j).1 (domain n hs j).2
  have prob := finiteGridLocalLaw_highProbability P G bad hG card tail
  have grow : Tendsto (fun n : ℕ ↦ (n:ℝ)^(ε/2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop
  have sub : ∀ᶠ n in atTop, (G n \ ⋃ j, bad n j) ⊆ good n := by
    filter_upwards [hscale, hdim, hsqrt, eventually_gt_atTop (0 : ℕ),
      grow.eventually (eventually_ge_atTop (2*Γ))] with n hs hd hm hn hlarge
    intro ω hω j
    obtain ⟨lo, hi⟩ := domain n hs j
    have herr : ‖m n ω (width n j) - m₀ n ω (width n j)‖ ≤ (n:ℝ)^(ε/2)/((n:ℝ)*width n j) := by
      by_contra! h
      exact hω.2 (Set.mem_iUnion.mpr ⟨j, hω.1, h⟩)
    have count := signedSampleSchur_count_of_local_law n (X n ω) (Y n ω) (x n) (y n) (e n ω)
      (m₀ n ω (width n j)) hn hd.1 ((hη n).trans_le ((grid n).radius_bounds j).1) hC hΓ hA
      (Real.rpow_nonneg (Nat.cast_nonneg n) _) hd.2 (hm ω hω.1 _ lo hi) herr
    have absorb : 2*Γ*(n:ℝ)^(ε/2) ≤ (n:ℝ)^ε := calc
      _ ≤ (n:ℝ)^(ε/2)*(n:ℝ)^(ε/2) :=
        mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = _ := by rw [← Real.rpow_add (Nat.cast_pos.mpr hn), add_halves]
    exact count.trans (add_le_add le_rfl absorb)
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [sub, tail] with n hs htail
    have bound := finiteGridLocalLaw_failure_le (P n) (G n) (bad n) _ htail
    exact (measureReal_mono (compl_subset_compl.mpr hs)).trans
      (by simpa only [J, Fintype.card_fin] using bound)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds prob.1
      (.of_forall fun _ ↦ measureReal_nonneg)
    filter_upwards [sub] with n hs using measureReal_mono (compl_subset_compl.mpr hs)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' prob.2 tendsto_const_nhds
    · filter_upwards [sub] with n hs using measureReal_mono hs
    · exact .of_forall fun _ ↦ measureReal_le_one

end Papers.arxiv_2612_50207
