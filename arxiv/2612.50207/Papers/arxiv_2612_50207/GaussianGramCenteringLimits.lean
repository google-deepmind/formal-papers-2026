/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CenteredGramContrastSpectrum
public import Papers.arxiv_2612_50207.GaussianGramArray
public import Papers.arxiv_2612_50207.GramRidgeWeakTransfer
public import Papers.arxiv_2612_50207.HatSpectralEdgeProbability
public import Papers.arxiv_2612_50207.WeakBulkScalarCompact
import Mathlib.Tactic

/-! # Transfer of Gaussian Gram limits to the sample-centered observations -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set Matrix
open scoped Topology BoundedContinuousFunction

private theorem gram_prob_comp {Ω D : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] [∀ k, MeasurableSpace (D k)]
    {P : ∀ k, Measure (Ω k)} {Q : ∀ k, Measure (D k)}
    {Z : ∀ k, Ω k → D k} (hZ : ∀ k, MeasurePreserving (Z k) (P k) (Q k))
    {G : ∀ k, D k → ℝ} (h : TendsToZeroInProbability Q G) :
    TendsToZeroInProbability P (fun k ω ↦ G k (Z k ω)) := by
  intro t ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h t ht) (fun _ ↦ zero_le)
  exact fun k ↦ (hZ k).measure_preimage_le {x | t ≤ |G k x|}

private theorem gram_weak_scale {α : Type*} {l : Filter α} {N : α → ℕ}
    {s : ∀ a, Fin (N a) → ℝ} {c : α → ℝ} {b : ℝ} (hb : 0 ≤ b) {ν : Measure ℝ}
    (hn : ∀ᶠ a in l, 0 < N a) (hs : ∀ a j, 0 ≤ s a j)
    (hc : ∀ a, c a ∈ Icc 0 1) (hc1 : Tendsto c l (𝓝 1))
    (htop : Tendsto (fun a ↦ ⨆ j, s a j) l (𝓝 b)) (hweak : HasWeakHatLimit l N s ν) :
    HasWeakHatLimit l N (fun a j ↦ c a * s a j) ν := by
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hf⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (f.continuous.continuousOn : ContinuousOn f (Icc 0 (b+1)))) (ε/2) (half_pos hε)
  have hb' : 0 < b+1 := by linarith
  have hnear := Metric.tendsto_nhds.mp hc1 (δ/(b+1)) (div_pos hδ hb')
  filter_upwards [hn, htop.eventually_lt_const (show b < b+1 by linarith), hnear,
    Metric.tendsto_nhds.mp (hweak f) (ε/2) (half_pos hε)] with a ha hat hca hfixed
  have hclose (j : Fin (N a)) : dist (f (c a * s a j)) (f (s a j)) ≤ ε/2 := by
    have hj := (le_ciSup (finite_range (s a)).bddAbove j).trans hat.le
    have hnon := hs a j
    apply le_of_lt
    apply hf _ ⟨mul_nonneg (hc a).1 hnon, (mul_le_of_le_one_left hnon (hc a).2).trans hj⟩
      _ ⟨hnon, hj⟩
    rw [Real.dist_eq, ← sub_one_mul, abs_mul, abs_of_nonneg hnon]
    exact (mul_le_mul_of_nonneg_left hj (abs_nonneg _)).trans_lt ((lt_div_iff₀ hb').mp hca)
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add_of_le_of_lt (dist_mean_le ha _ _ hclose) hfixed).trans_eq (add_halves ε))

/-- A Gaussian matrix with m+1 rows has, after sample centering with divisor m+1, the
same weak spectral limit and the same upper edge as an independent Gaussian matrix
with m rows and divisor m, whenever m tends to infinity. The limit measure and the
upper edge may be specified independently. -/
theorem gaussianGram_centered_limits_of_raw {m q : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {b : ℝ} (hb : 0 ≤ b) (ν : Measure ℝ)
    (htop : TendsToZeroInProbability (fun k ↦ gaussianDesignLaw (m k) (q k))
      (fun k Y ↦ (⨆ j, rowGramSpectrum (m k) Y j) - b))
    (hweak : ∀ f : ℝ →ᵇ ℝ, TendsToZeroInProbability (fun k ↦ gaussianDesignLaw (m k) (q k))
      (fun k Y ↦ (m k : ℝ)⁻¹ * ∑ j, f (rowGramSpectrum (m k) Y j) - ∫ s, f s ∂ν)) :
    let P := fun k ↦ gaussianDesignLaw (m k+1) (q k)
    let S := fun k (Y : Matrix (Fin (m k+1)) (Fin (q k)) ℝ) ↦
      rowGramSpectrum (m k+1) (sampleCenter (m k+1) * Y)
    TendsToZeroInProbability P (fun k Y ↦ (⨆ j, S k Y j) - b) ∧
      ∀ f : ℝ →ᵇ ℝ, TendsToZeroInProbability P (fun k Y ↦
        ((m k+1 : ℕ) : ℝ)⁻¹ * ∑ j, f (S k Y j) - ∫ s, f s ∂ν) := by
  classical
  intro P S
  let Ω k := Matrix (Fin (m k+1)) (Fin (q k)) ℝ
  let I (d : Σ k, Ω k) : ℕ := d.1
  let L := asymptoticEventFilter P
  let O k := Classical.choose (exists_centeringContrast (m k))
  have hO k : IsCenteringContrast (O k) := Classical.choose_spec (exists_centeringContrast (m k))
  let Z k (Y : Ω k) := (O k)ᵀ * Y
  have hZ k : MeasurePreserving (Z k) (P k) (gaussianDesignLaw (m k) (q k)) :=
    (hO k).measurePreserving_gaussianDesignLaw
  let s (d : Σ k, Ω k) := rowGramSpectrum (m d.1) (Z d.1 d.2)
  let c (d : Σ k, Ω k) := (m d.1 : ℝ) / ((m d.1+1 : ℕ) : ℝ)
  have htop' : Tendsto (fun d ↦ ⨆ j, s d j) L (𝓝 b) :=
    (tendsto_asymptoticEventFilter P (fun k Y ↦ ⨆ j, rowGramSpectrum (m k) (Z k Y) j) b).mpr
      (gram_prob_comp (G := fun k Y ↦ (⨆ j, rowGramSpectrum (m k) Y j) - b) hZ htop)
  have hw' : HasWeakHatLimit L (m ∘ I) s ν := by
    intro f
    have hw := gram_prob_comp (Z := Z) (G := fun k Y ↦
      (m k : ℝ)⁻¹ * ∑ j, f (rowGramSpectrum (m k) Y j) - ∫ z, f z ∂ν) hZ (hweak f)
    exact (tendsto_asymptoticEventFilter P (fun k Y ↦
      (m k : ℝ)⁻¹ * ∑ j, f (rowGramSpectrum (m k) (Z k Y) j)) (∫ z, f z ∂ν)).mpr hw
  have hm' : Tendsto (m ∘ I) L atTop := hm.comp (eventFilter_tendsto_sampleIndex P)
  have hpos := hm'.eventually (eventually_gt_atTop 0)
  have hbound (d) : c d ∈ Icc 0 1 := by
    dsimp [c]
    push_cast
    constructor
    · positivity
    · apply (div_le_one (by positivity)).mpr
      linarith
  have hc : Tendsto c L (𝓝 1) := by
    simpa [c, Function.comp_def, I] using (tendsto_natCast_div_add_atTop (1:ℝ)).comp hm'
  have hsw := gram_weak_scale (l := L) (N := m ∘ I) (s := s) (c := c) (ν := ν) hb hpos (fun d j ↦
    (rowGram_posSemidef (m d.1) (Z d.1 d.2)).eigenvalues_nonneg j) hbound hc htop' hw'
  constructor
  · apply (tendsto_asymptoticEventFilter P (fun k Y ↦ ⨆ j, S k Y j) b).mp
    apply (show Tendsto (fun d ↦ c d * (⨆ j, s d j)) L (𝓝 b) by simpa using hc.mul htop').congr'
    filter_upwards [hpos] with d hd
    have hd' : 0 < m d.1 := hd
    let _ : Nonempty (Fin (m d.1)) := ⟨⟨0,hd'⟩⟩
    change _ = ⨆ j, rowGramSpectrum (m d.1+1) (sampleCenter (m d.1+1) * d.2) j
    rw [centeredRowGramSpectrum_iSup hd' _ _ (hO d.1)]
    simp only [rowGramSpectrum_change_divisor hd' (m d.1+1)]
    change c d * (⨆ j, s d j) = ⨆ j, c d * s d j
    obtain ⟨i, hi⟩ : ∃ i, s d i = ⨆ j, s d j := exists_eq_ciSup_of_finite
    apply le_antisymm
    · rw [← hi]
      exact le_ciSup (finite_range (fun j ↦ c d * s d j)).bddAbove i
    · exact ciSup_le fun j ↦ mul_le_mul_of_nonneg_left (le_ciSup (finite_range (s d)).bddAbove j)
        (hbound d).1
  · intro f
    apply (tendsto_asymptoticEventFilter P (fun k Y ↦
      ((m k+1 : ℕ):ℝ)⁻¹ * ∑ j, f (S k Y j)) (∫ z, f z ∂ν)).mp
    have hsum := ((tendsto_const_nhds (x := (1:ℝ))).sub hc).mul_const (f 0) |>.add (hc.mul (hsw f))
    rw [sub_self, zero_mul, one_mul, zero_add] at hsum
    apply hsum.congr'
    filter_upwards [hpos] with d hd
    have hd' : 0 < m d.1 := hd
    change (1-c d)*f 0 + c d * ((m d.1 : ℝ)⁻¹ * ∑ j, f (c d*s d j)) =
      ((m d.1+1 : ℕ):ℝ)⁻¹ * ∑ j, f (rowGramSpectrum (m d.1+1)
        (sampleCenter (m d.1+1) * d.2) j)
    rw [centeredRowGramSpectrum_sum _ _ (hO d.1)]
    simp only [rowGramSpectrum_change_divisor hd' (m d.1+1)]
    change (1-c d)*f 0 + c d * ((m d.1 : ℝ)⁻¹ * ∑ j, f (c d*s d j)) =
      ((m d.1+1 : ℕ):ℝ)⁻¹ * (f 0 + ∑ j, f (c d*s d j))
    have hnorm (x v : ℝ) : (1-c d)*x + c d*((m d.1:ℝ)⁻¹*v) =
        ((m d.1+1:ℕ):ℝ)⁻¹ * (x+v) := by
      dsimp only [c]
      push_cast
      field_simp [Nat.cast_ne_zero.mpr hd'.ne', show (m d.1:ℝ)+1 ≠ 0 by positivity]
      ring
    exact hnorm _ _

end Papers.arxiv_2612_50207
