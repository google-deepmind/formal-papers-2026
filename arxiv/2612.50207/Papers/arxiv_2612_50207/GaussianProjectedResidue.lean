/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.AlignedExteriorSchur
public import Papers.arxiv_2612_50207.GaussianFullRootOutlier
public import Papers.arxiv_2612_50207.OutlierSignalResidue
public import Papers.arxiv_2612_50207.ProjectedPencilResidue
public import Papers.arxiv_2612_50207.ResidueProbability
public import Papers.arxiv_2612_50207.SignalOverlapCoordinates
import Mathlib.Tactic

/-! # The two signal overlaps at the informative leading root (Proposition A.2) -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "I" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- At fixed positive penalties above threshold, the outer product of the two signal
overlaps converges to the residue of the inverse population Schur complement. The
single probability bound covers all four entries, all normalized leading directions,
and both choices of centering. The unit null vector can be chosen with either sign. -/
theorem gaussian_paired_projected_residue_of_above_threshold
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (I n)) (μ : ∀ n, EuclideanSpace ℝ (I n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    {g k x y : ℝ} (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ ((p n + 1 : ℕ) : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n + 1 : ℕ) : ℝ)/n) atTop (𝓝 k))
    (hsup : scalarCriticalSquaredCorrelation g k x y (stationaryPoint g k (x,y)) < ρ^2) :
    let dim := fun n : ℕ ↦ (by simp only [Fintype.card_sum, Fintype.card_fin]; omega :
      2 ≤ Fintype.card (I n))
    let S := outlierSignalSchur g k x y ρ
    let s := scalarSpectral g k x y (performanceCoordinate g k ρ (x,y))
    let D : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ deriv (fun t ↦ S t i j) s
    let l := fun n (w : (I n) → ℝ) ↦
      ![(u n).ofLp ⬝ᵥ (w ∘ Sum.inl), (v n).ofLp ⬝ᵥ (w ∘ Sum.inr)]
    ∀ h : Fin 2 → ℝ, h ⬝ᵥ h = 1 → S s *ᵥ h = 0 →
      let L := (h ⬝ᵥ (D *ᵥ h))⁻¹ • vecMulVec h h
      0 < h ⬝ᵥ (D *ᵥ h) ∧ ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c w i j,
        IsNormalizedLeadingRidgeDirection (empiricalGram (ccaAnalysisRows (R n) (μ n) c ω))
          (dim n) (x,y) w ∧ ε ≤ |vecMulVec (l n w) (l n w) i j - L i j|}) atTop (𝓝 0) := by
  intro dim S s D l h hn hker L
  let e := (candidateEdgeValues g k (x,y)).1
  obtain ⟨hden,hpole⟩ := outlierSignalSchur_inverse_residue hg hk hx hy hsup h hn hker
  refine ⟨hden,?_⟩
  have hres : Tendsto (fun t ↦ (t-s) • (S t)⁻¹) (𝓝[>] s) (𝓝 L) :=
    hpole.mono_left (nhdsWithin_mono _ (fun _ ht ↦ ne_of_gt ht))
  obtain ⟨hw,hr⟩ := performanceCoordinate_outlier_spec (z := (x,y)) hg hk hx hy hsup
  obtain ⟨hes,hneg,hpos⟩ := outlier_schur_signs hg hk hx hy hw hr
  obtain ⟨a,hea,has⟩ := exists_between (show e < s from hes)
  let Z := fun c n ↦ ccaAnalysisRows (R n) (μ n) c
  let r := fun c n (ω : Ω n) (i : Fin 2) ↦ selectedRidgeRoot x y (i.castLE (dim n))
    (empiricalGram (Z c n ω))
  let fit := fun c n (ω : Ω n) w ↦ IsNormalizedLeadingRidgeDirection
    (empiricalGram (Z c n ω)) (dim n) (x,y) w
  have bulkRatio {d : ℕ → ℕ} {γ : ℝ}
      (hratio : Tendsto (fun n ↦ ((d n + 1 : ℕ) : ℝ)/n) atTop (𝓝 γ)) :
      Tendsto (fun n ↦ (d n : ℝ)/n) atTop (𝓝 γ) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_right, sub_zero] using
      hratio.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  obtain ⟨A,B,hA,hB,hAu,hBv,hext⟩ :=
    gaussian_paired_aligned_exterior_schur_of_fanSunWang hFSW P R μ u v hu hv hρ hi hl
  let U := fun n ↦ frame (A n) (B n)
  have hU (n : ℕ) : (U n)ᵀ * U n = 1 := by
    simp [U,frame,fromBlocks_transpose,fromBlocks_multiply,hA n,hB n]
  have extlim := hext hg hk hx hy (bulkRatio hp) (bulkRatio hq)
  let E := fun t c n (ω : Ω n) ↦ (signalSchurComplement (empiricalShiftedBlocks
    (Z c n ω) x y t (U n) (order (p n) (q n))))⁻¹
  obtain ⟨w₀,_,_,hunique,_,hfirst,_⟩ := gaussian_paired_full_root_tendsto_outlier_of_above_threshold
    hFSW P R μ u v hu hv hρ hi hl hg hk hx hy hp hq hsup
  have heqw := hunique _ hw hr
  rw [← heqw] at hfirst
  have one (c : Bool) (i j : Fin 2) :
      ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ w, fit c n ω w ∧
        ε ≤ |vecMulVec (l n w) (l n w) i j - L i j|}) atTop (𝓝 0) := by
    have hlow := ((extlim a hea c).root_count (hneg a hea has)
      (fun n ↦ IsUnit.of_mul_eq_one_right _ (hU n)) hx hy dim).2
    have hgap : Tendsto (fun n ↦ P n {ω | a ≤ r c n ω 1}) atTop (𝓝 0) := by
      have hbad := (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) _)).mp hlow
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad (fun _ ↦ zero_le)
        (fun n ↦ measure_mono (fun _ hh ↦ Or.inr hh))
    have hentry : Tendsto (fun t ↦ (t-s) * (S t)⁻¹ i j) (𝓝[>] s) (𝓝 (L i j)) :=
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hres i) j)
    apply projected_entry_tendsto_of_exterior_residue P
      (fun n ω ↦ r c n ω 0) (fun n ω ↦ r c n ω 1) (fit c)
      (fun n v ↦ vecMulVec (l n v) (l n v) i j)
      (fun t n ω ↦ E t c n ω i j) (fun t ↦ (S t)⁻¹ i j) (K := 1/min x y) has
      (hfirst c) hgap (fun t ht ↦ (extlim t (hes.trans ht) c).inverse_entry
        (hpos t ht).det_pos.ne' i j) hentry
    intro n ω w hfit t h₂ h₁ ht
    have hb := empirical_projected_resolvent_residue_bound (Z c n ω) (U n) (order (p n) (q n))
      (hU n) hx hy hfit h₂.le h₁ ht i j
    obtain ⟨h₀,h₁'⟩ := signal_overlap_coordinates (A n) (B n) (u n) (v n) w
      (hA n) (hB n) (hAu n) (hBv n)
    have halign (k : Fin 2) : ((U n)ᵀ *ᵥ w) (order (p n) (q n) (Sum.inl k)) = l n w k := by
      fin_cases k
      · exact h₀
      · exact h₁'
    simpa only [halign, vecMulVec_apply] using hb
  intro ε hε
  let bad (k : Bool × Fin 2 × Fin 2) n := {ω : Ω n | ∃ w, fit k.1 n ω w ∧
    ε ≤ |vecMulVec (l n w) (l n w) k.2.1 k.2.2 - L k.2.1 k.2.2|}
  have hsum : Tendsto (fun n ↦ ∑ k, P n (bad k n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ
      (fun (k : Bool × Fin 2 × Fin 2) _ ↦ one k.1 k.2.1 k.2.2 ε hε)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
  intro n
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le (P n) (fun k ↦ bad k n))
  rintro ω ⟨c,w,i,j,hfit,hbad⟩
  exact mem_iUnion.mpr ⟨(c,i,j),w,hfit,hbad⟩

end Papers.arxiv_2612_50207.SphericalDesign
