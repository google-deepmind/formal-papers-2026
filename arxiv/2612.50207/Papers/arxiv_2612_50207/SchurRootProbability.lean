/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SchurRootCount
public import Papers.arxiv_2612_50207.SphericalSchurDeterminant
import Mathlib.Tactic

/-! # The sample roots at a fixed threshold between signal and bulk

Lemma B.2 uses entrywise convergence of the signal Schur complement at an exterior
spectral parameter. Continuity of its determinant transfers its strict sign to the sample.
The deterministic Schur root count then controls both one-sided root tails.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix Set Filter MeasureTheory
open scoped Topology

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- Entrywise convergence in probability of a 2×2 matrix gives determinant convergence.
The four entries may be dependent and the probability space may vary with n. -/
theorem det_two_tendsToZero_of_entries (P : ∀ n, Measure (Ω n))
    (A : ∀ n, Ω n → Two) (M : Two)
    (h : ∀ i j, TendsToZeroInProbability P (fun n ω ↦ A n ω i j - M i j)) :
    TendsToZeroInProbability P (fun n ω ↦ (A n ω).det - M.det) := by
  classical
  intro ε hε
  let vec (D : Two) (k : Fin 2 × Fin 2) := D k.1 k.2
  let det₂ (v : Fin 2 × Fin 2 → ℝ) := v (0,0)*v (1,1) - v (0,1)*v (1,0)
  have hc : Continuous det₂ := by unfold det₂; fun_prop
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := vec M)) ε hε
  let bad (k : Fin 2 × Fin 2) n := {ω | δ ≤ |A n ω k.1 k.2 - M k.1 k.2|}
  have hs : Tendsto (fun n ↦ ∑ k, P n (bad k n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun (k : Fin 2 × Fin 2) _ ↦ h k.1 k.2 δ hδ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ ↦ zero_le)
  intro n
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le (P n) (fun k ↦ bad k n))
  intro ω hω
  rw [mem_iUnion]
  by_contra! hn
  have hv : dist (vec (A n ω)) (vec M) < δ := by
    rw [dist_eq_norm, pi_norm_lt_iff hδ]
    exact fun k ↦ lt_of_not_ge (hn k)
  have hsmall := hnear hv
  change ε ≤ |(A n ω).det - M.det| at hω
  exact hω.not_gt (by simpa only [Real.dist_eq, det₂, vec, Matrix.det_fin_two] using hsmall)

variable {p q : ℕ → ℕ} {κ : ℕ → Type*} [∀ n, Fintype (κ n)]
local notation "J" n => Fin (p n) ⊕ Fin (q n)
local notation "N" n => Fintype.card (J n)

/-- The empirical shifted pencil in signal and bulk coordinates, with covariance divisor n. -/
noncomputable def empiricalShiftedBlocks {n a b : ℕ} {ι : Type*}
    (Z : Matrix (Fin n) (Fin a ⊕ Fin b) ℝ) (x y u : ℝ)
    (U : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ) (e : Fin 2 ⊕ ι ≃ Fin a ⊕ Fin b) :
    Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℝ :=
  let S := empiricalGram Z
  (Uᵀ * (u • ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y - ridgeCrossMatrix S) * U).submatrix e e

/-- Fixed-penalty exterior spectral input. The probability of failure of bulk positivity
vanishes and the four empirical Schur entries converge to their deterministic limits. -/
structure HasExteriorSchurLimit (P : ∀ n, Measure (Ω n))
    (Z : ∀ n, Ω n → Matrix (Fin n) (J n) ℝ)
    (U : ∀ n, Matrix (J n) (J n) ℝ) (e : ∀ n, Fin 2 ⊕ κ n ≃ J n) (x y u : ℝ) (M : Two) : Prop where
  bulk : Tendsto (fun n ↦ (P n).real {ω |
    ¬(empiricalShiftedBlocks (Z n ω) x y u (U n) (e n)).toBlocks₂₂.PosDef}) atTop (𝓝 0)
  entries : ∀ i j, TendsToZeroInProbability P (fun n ω ↦
    signalSchurComplement (empiricalShiftedBlocks (Z n ω) x y u (U n) (e n)) i j - M i j)

/-- A strictly negative limiting Schur determinant gives exactly one exceeding sample root
with probability tending to one. The second conclusion bounds the probability of either
failure of the strict order d₂ < u < d₁. -/
theorem HasExteriorSchurLimit.root_count {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : ∀ n, Ω n → Matrix (Fin n) (J n) ℝ} {U : ∀ n, Matrix (J n) (J n) ℝ}
    {e : ∀ n, Fin 2 ⊕ κ n ≃ J n} {x y u : ℝ} {M : Two}
    (h : HasExteriorSchurLimit P Z U e x y u M) (hM : M.det < 0) (hU : ∀ n, IsUnit (U n))
    (hx : 0 < x) (hy : 0 < y) (dim : ∀ n, 2 ≤ N n) :
    let r n (ω : Ω n) (k : Fin (N n)) := selectedRidgeRoot x y k (empiricalGram (Z n ω))
    let i n := (0 : Fin 2).castLE (dim n)
    let j n := (1 : Fin 2).castLE (dim n)
    Tendsto (fun n ↦ (P n).real {ω | (Finset.univ.filter fun k ↦ u < r n ω k) = {i n} ∧
      r n ω (j n) < u}) atTop (𝓝 1) ∧
    Tendsto (fun n ↦ (P n).real {ω | r n ω (i n) ≤ u ∨ u ≤ r n ω (j n)}) atTop (𝓝 0) := by
  classical
  intro r i j
  let H n (ω : Ω n) := empiricalShiftedBlocks (Z n ω) x y u (U n) (e n)
  let A n (ω : Ω n) := signalSchurComplement (H n ω)
  let good n := {ω | (Finset.univ.filter fun k ↦ u < r n ω k) = {i n} ∧ r n ω (j n) < u}
  have hdet := det_two_tendsToZero_of_entries P A M h.entries (-M.det) (neg_pos.mpr hM)
  have ht : Tendsto (fun n ↦ (P n).real {ω | -M.det ≤ |(A n ω).det - M.det|}) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) _)).mpr hdet
  have hs := h.bulk.add ht
  rw [zero_add] at hs
  have hfail : Tendsto (fun n ↦ (P n).real (good n)ᶜ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ ↦ measureReal_nonneg)
    intro n
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    intro ω hω
    by_contra hout
    rw [mem_union, not_or] at hout
    have hb : (H n ω).toBlocks₂₂.PosDef := not_not.mp hout.1
    have hsmall : |(A n ω).det-M.det| < -M.det := lt_of_not_ge hout.2
    have hd : (A n ω).det < 0 := by linarith [(abs_lt.mp hsmall).2]
    exact hω (sampleRidgeRoots_above_eq_singleton_of_schur_det_neg (Z n ω) hx hy u (U n)
      (hU n) (e n) hb hd)
  constructor
  · have hlo := (tendsto_const_nhds (x := (1:ℝ))).sub hfail
    rw [sub_zero] at hlo
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds _ (fun _ ↦ measureReal_le_one)
    intro n
    have hcover := measureReal_union_le (μ := P n) (good n) (good n)ᶜ
    rw [union_compl_self, probReal_univ] at hcover
    change 1 - _ ≤ (P n).real (good n)
    linarith only [hcover]
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfail (fun _ ↦ measureReal_nonneg)
    intro n
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω hg
    have hmem : i n ∈ Finset.univ.filter (fun k ↦ u < r n ω k) := hg.1.symm ▸ Finset.mem_singleton_self _
    exact hω.elim (Finset.mem_filter.mp hmem).2.not_ge hg.2.not_ge

/-- Testing thresholds arbitrarily near either end of an open interval gives the
lower tail of the first root and the upper tail of the second at every positive tolerance. -/
theorem root_tails_of_interior_straddling (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (first second : ∀ n, Ω n → ℝ) {edge signal : ℝ} (hes : edge < signal)
    (h : ∀ u ∈ Ioo edge signal, Tendsto (fun n ↦ (P n).real
      {ω | first n ω ≤ u ∨ u ≤ second n ω}) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | first n ω < signal-ε}) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (P n).real {ω | edge+ε < second n ω}) atTop (𝓝 0) := by
  obtain ⟨v,hv,hv'⟩ := exists_between (max_lt hes (show signal-ε < signal by linarith))
  obtain ⟨w,hw,hw'⟩ := exists_between (lt_min hes (show edge < edge+ε by linarith))
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h v ⟨(le_max_left _ _).trans_lt hv,hv'⟩) (fun _ ↦ measureReal_nonneg)
    intro n
    exact measureReal_mono (fun ω hω ↦ Or.inl (le_trans (le_of_lt hω) ((le_max_right _ _).trans hv.le)))
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h w ⟨hw,hw'.trans_le (min_le_left _ _)⟩) (fun _ ↦ measureReal_nonneg)
    intro n
    exact measureReal_mono (fun ω hω ↦ Or.inr (le_trans (hw'.le.trans (min_le_right _ _)) (le_of_lt hω)))

namespace SphericalPath

/-- On the certified spherical path, exterior Schur limits at fixed penalties and
thresholds imply uniform separation for both centering conventions simultaneously.
The assumptions here concern the bulk and the four Schur entries; the two sample-root
tails required by `uniform_separation` follow from these assumptions. -/
theorem uniform_separation_of_schur_limits (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (U : ∀ n, Matrix (J n) (J n) ℝ) (hU : ∀ n, IsUnit (U n))
    (e : ∀ n, Fin 2 ⊕ κ n ≃ J n) (dim : ∀ n, 2 ≤ N n)
    (edge signal : ℝ → ℝ) (h : PhysicalBranch edge signal)
    (hlim : ∀ t ∈ Icc (1/10 : ℝ) 3, ∀ c : Bool,
      ∀ w ∈ Ioo (signal t) (edge t), HasExteriorSchurLimit P
        (fun n ↦ ccaAnalysisRows (R n) (μ n) c) U e (penalty t).1 (penalty t).2
        (spectralValue t w) (limitingSchur t w)) :
    ∃ g : ℝ, 0 < g ∧ Tendsto (fun n ↦ (P n).real {ω | ∀ c : Bool,
      uniformRidgeSeparation (ccaAnalysisRows (R n) (μ n) c ω) (dim n) path g}) atTop (𝓝 1) := by
  let r (t : ℝ) (c : Bool) n (ω : Ω n) (k : Fin (N n)) :=
    selectedRidgeRoot (penalty t).1 (penalty t).2 k (empiricalGram (ccaAnalysisRows (R n) (μ n) c ω))
  have tails (t : ℝ) (ht : t ∈ Icc (1/10 : ℝ) 3) (c : Bool) (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (P n).real {ω | r t c n ω ((0 : Fin 2).castLE (dim n)) <
        spectralValue t (signal t) - ε}) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (P n).real {ω | spectralValue t (edge t) + ε <
        r t c n ω ((1 : Fin 2).castLE (dim n))}) atTop (𝓝 0) := by
    apply root_tails_of_interior_straddling P (fun n ω ↦ r t c n ω ((0 : Fin 2).castLE (dim n)))
      (fun n ω ↦ r t c n ω ((1 : Fin 2).castLE (dim n)))
      (edge := spectralValue t (edge t)) (signal := spectralValue t (signal t)) _ _ ε hε
    · exact (informative_of_edge ht (h.edge_pos t ht) (h.edge_singular t ht)
        (h.spectral_order t ht) (h.signal_eq t ht)).2.2
    · intro u hu
      obtain ⟨w,hw,hval,hM⟩ := h.exists_negative_schur ht hu
      have hS := hlim t ht c w hw
      rw [hval] at hS
      have ht₀ : 0 < t := by linarith [ht.1]
      have hxy : 0 < (penalty t).1 ∧ 0 < (penalty t).2 := by
        unfold penalty
        exact ⟨by dsimp; positivity, by dsimp; positivity⟩
      exact (hS.root_count hM hU hxy.1 hxy.2 dim).2
  exact uniform_separation P R μ dim edge signal h
    (fun t ht c ε hε ↦ (tails t ht c ε hε).1) (fun t ht c ε hε ↦ (tails t ht c ε hε).2)

end SphericalPath
end Papers.arxiv_2612_50207
