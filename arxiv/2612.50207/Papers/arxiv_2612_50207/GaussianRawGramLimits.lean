/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GramCompanionTransfer
public import Papers.arxiv_2612_50207.GramLawInterface
public import Papers.arxiv_2612_50207.GramSubsequenceTransfer
public import Papers.arxiv_2612_50207.FanJohnstoneInput
public import Papers.arxiv_2612_50207.GaussianRowRotation
import Mathlib.Tactic

/-! # The companion Gaussian Gram limits with known means -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

/-- The feature eigenvalues in the common interface are the row Gram eigenvalues
of the features-by-observations matrix, with the observation count as divisor. -/
theorem featureEigenvalues_eq_rowGramSpectrum {q n : ℕ} (Z : Matrix (Fin q) (Fin n) ℝ) :
    featureEigenvalues Z = rowGramSpectrum n Z := by
  have aux {A B : Matrix (Fin q) (Fin q) ℝ} (hA : A.IsHermitian)
      (hB : B.IsHermitian) (he : A = B) : hA.eigenvalues = hB.eigenvalues := by
    subst B
    rfl
  unfold featureEigenvalues rowGramSpectrum
  apply aux
  rw [conjTranspose_eq_transpose_of_trivial]

private theorem rowGramSup_le_transpose {r q : ℕ} (hr : 0 < r) (hq : 0 < q)
    (d : ℕ) (Y : Matrix (Fin r) (Fin q) ℝ) :
    (⨆ i, rowGramSpectrum d Y i) ≤ ⨆ j, rowGramSpectrum d Yᵀ j := by
  classical
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let _ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let t := ⨆ j, rowGramSpectrum d Yᵀ j
  have hle (j : Fin q) : rowGramSpectrum d Yᵀ j ≤ t := le_ciSup (finite_range _).bddAbove j
  have ht : 0 ≤ t := ((rowGram_posSemidef d Yᵀ).eigenvalues_nonneg ⟨0,hq⟩).trans (hle _)
  let f (s : ℝ) : ℝ := if t < s then 1 else 0
  have hf : f 0 = 0 := ite_eq_right (not_lt.mpr ht)
  have hzero (j : Fin q) : f (rowGramSpectrum d Yᵀ j) = 0 := ite_eq_right (not_lt.mpr (hle j))
  have h := rowGramSpectrum_transpose_sum d Y f
  simp only [hf, hzero, Finset.sum_const_zero, mul_zero, add_zero] at h
  apply ciSup_le
  intro i
  by_contra! hi
  have hone : f (rowGramSpectrum d Y i) = 1 := ite_eq_left hi
  have hsum : f (rowGramSpectrum d Y i) ≤ ∑ j, f (rowGramSpectrum d Y j) :=
    Finset.single_le_sum (f := fun j ↦ f (rowGramSpectrum d Y j))
      (fun j _ ↦ by dsimp [f]; split <;> norm_num) (Finset.mem_univ i)
  linarith

/-- The two rectangular Gram matrices have the same largest eigenvalue. -/
theorem rowGramSpectrum_iSup_transpose {r q : ℕ} (hr : 0 < r) (hq : 0 < q)
    (d : ℕ) (Y : Matrix (Fin r) (Fin q) ℝ) :
    (⨆ i, rowGramSpectrum d Y i) = ⨆ j, rowGramSpectrum d Yᵀ j := by
  apply le_antisymm (rowGramSup_le_transpose hr hq d Y)
  simpa using rowGramSup_le_transpose hq hr d Yᵀ

/-- Reading an independent Gaussian matrix by columns interchanges the two indices
in its product distribution. -/
theorem gaussianDesignLaw_transpose (r q : ℕ) :
    MeasurePreserving (fun Y : Matrix (Fin r) (Fin q) ℝ ↦ Yᵀ)
      (gaussianDesignLaw r q) (gaussianDesignLaw q r) := transpose_gaussian_array

private theorem transpose_tendsToZero (N q : ℕ → ℕ)
    (X : ∀ k, Matrix (Fin (q k)) (Fin (N k)) ℝ → ℝ)
    (h : TendsToZeroInProbability (fun k ↦ gaussianDesignLaw (q k) (N k)) X) :
    TendsToZeroInProbability (fun k ↦ gaussianDesignLaw (N k) (q k))
      (fun k Y ↦ X k Yᵀ) := by
  intro t ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h t ht)
    (fun _ ↦ bot_le) (fun k ↦ ?_)
  exact (gaussianDesignLaw_transpose (N k) (q k)).measure_preimage_le {Z | t ≤ |X k Z|}

/-- Under the standard one-view Gaussian Gram theorem, the largest observation
eigenvalue and the full empirical observation spectrum have their Marchenko–Pastur
limits on every diverging sample-size schedule with positive limiting aspect ratio. -/
theorem gaussianRawGramLimits_of_standard (hstd : StandardGaussianFeatureGramLimits)
    (N q : ℕ → ℕ) (hn : ∀ k, 0 < N k) (hN : Tendsto N atTop atTop) {γ : ℝ} (hγ : 0 < γ)
    (hratio : Tendsto (fun k ↦ (q k : ℝ)/N k) atTop (𝓝 γ)) :
    let P := fun k ↦ gaussianDesignLaw (N k) (q k)
    TendsToZeroInProbability P (fun k Y ↦ (⨆ i, rowGramSpectrum (N k) Y i) - (1+Real.sqrt γ)^2) ∧
      ∀ f : ℝ →ᵇ ℝ, TendsToZeroInProbability P (fun k Y ↦
        (N k : ℝ)⁻¹ * ∑ i, f (rowGramSpectrum (N k) Y i) - ∫ s, f s ∂(companionMarchenkoPastur γ)) := by
  intro P
  have hpos : ∀ᶠ k in atTop, 0 < q k := by
    filter_upwards [hratio.eventually (Ioi_mem_nhds hγ)] with k hk
    by_contra! h
    have hz : q k = 0 := by omega
    simp [hz] at hk
  have hmp : positiveFeatureMP γ = featureGramMarchenkoPastur γ :=
    (featureGramMarchenkoPastur_of_pos hγ).symm
  constructor
  · apply tendsToZeroInProbability_of_strictMono_sampleSize hN hpos
    intro φ hφ hNφ _ hqφ
    have h := (hstd (N ∘ φ) (q ∘ φ) γ (fun k ↦ hn (φ k)) hqφ hNφ hγ
      (hratio.comp hφ.tendsto_atTop)).1
    let X (k : ℕ) (Z : Matrix (Fin (q (φ k))) (Fin (N (φ k))) ℝ) :=
      (⨆ j, featureEigenvalues Z j) - (1+Real.sqrt γ)^2
    have hT := transpose_tendsToZero (N ∘ φ) (q ∘ φ) X h
    have heq (k : ℕ) (Y : Matrix (Fin (N (φ k))) (Fin (q (φ k))) ℝ) :
        X k Yᵀ = (⨆ i, rowGramSpectrum (N (φ k)) Y i) - (1+Real.sqrt γ)^2 := by
      change (⨆ j, featureEigenvalues Yᵀ j) - _ = _
      rw [featureEigenvalues_eq_rowGramSpectrum,
        ← rowGramSpectrum_iSup_transpose (hn (φ k)) (hqφ k)]
    simpa only [heq, Function.comp_apply, P] using hT
  · apply rowGramWeak_of_featureGramWeak P hn _ hγ hratio
    intro f
    apply tendsToZeroInProbability_of_strictMono_sampleSize hN hpos
    intro φ hφ hNφ _ hqφ
    have h := (hstd (N ∘ φ) (q ∘ φ) γ (fun k ↦ hn (φ k)) hqφ hNφ hγ
      (hratio.comp hφ.tendsto_atTop)).2 f
    let X (k : ℕ) (Z : Matrix (Fin (q (φ k))) (Fin (N (φ k))) ℝ) :=
      (q (φ k) : ℝ)⁻¹ * ∑ j, f (featureEigenvalues Z j) - ∫ s, f s ∂(positiveFeatureMP γ)
    have hT := transpose_tendsToZero (N ∘ φ) (q ∘ φ) X h
    simpa only [X, hmp, featureEigenvalues_eq_rowGramSpectrum, Function.comp_apply, P] using hT

end Papers.arxiv_2612_50207
