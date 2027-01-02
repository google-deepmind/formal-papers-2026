/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.TracePenaltyNet
public import Papers.arxiv_2612_50207.TraceNetBandwidth
public import Papers.arxiv_2612_50207.TraceNetFiniteTail
public import Papers.arxiv_2612_50207.TraceCompactMeasurable
public import Papers.arxiv_2612_50207.Tuning
import Mathlib.Tactic

/-! # Uniform Gaussian concentration of the fitted trace over a compact penalty set -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n) ⊕ Fin (q n)

/-- The probability of an error at any penalty pair tends to zero. The net points
lie in the search set and have mesh η²/log n in maximum-coordinate distance. -/
theorem gaussian_smoothedTrace_entry_uniform_tail
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (m : ∀ n, EuclideanSpace ℝ (J n))
    (S : ∀ n, Matrix (J n) (J n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n k, HasLaw (R n k) (multivariateGaussian (m n) (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (J n)) {D M : ℝ}
    (hD : ∀ᶠ n in atTop, ((p n:ℝ)+q n)/n ≤ D) (hM : 0 < M)
    (hSM : ∀ᶠ n in atTop, Matrix.instL2OpNormedAddCommGroup.norm (S n) ≤ M)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    {η : ℕ → ℝ} (hη : ∀ᶠ n in atTop, 0 < η n) (hzero : Tendsto η atTop (𝓝 0))
    (hquartic : Tendsto (fun n : ℕ ↦ (n:ℝ)*(η n)^4 / log n) atTop atTop)
    (c : Bool) (i j : Fin 2) :
    let G := fun n (z : ℝ × ℝ) (ω : Ω n) ↦ smoothedRidgeTraceMatrix n
      (empiricalGram (ccaAnalysisRows (R n) (m n) c ω)) (dim n) z.1 z.2 (η n) i j
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ∃ z ∈ K, ε ≤ |G n z ω - ∫ w, G n z w ∂P n|})
      atTop (𝓝 0) := by
  intro G ε hε
  obtain ⟨ℓ,hℓ,hfloor⟩ := hK.exists_forall_le' (continuous_fst.min continuous_snd).continuousOn
    (fun z hz ↦ lt_min (hpos z hz).1 (hpos z hz).2)
  have hk (z) (hz : z ∈ K) : ℓ ≤ z.1 ∧ ℓ ≤ z.2 := le_min_iff.mp (hfloor z hz)
  have hDpos : 0 < D := by
    obtain ⟨k,hk₀,hdk⟩ := ((eventually_gt_atTop (0:ℕ)).and hD).exists
    have hdim := dim k
    simp only [Fintype.card_sum, Fintype.card_fin] at hdim
    have hd₀ : 0 < (p k:ℝ)+q k := by exact_mod_cast (by omega : 0 < p k + q k)
    exact (div_pos hd₀ (Nat.cast_pos.mpr hk₀)).trans_le hdk
  obtain ⟨A,_,nets⟩ := exists_penaltyNet K hK
  let r := traceNetMesh η
  let a := (ℓ/(18*π^2*D^2*M))*(ε/2)^2
  have ha : 0 < a := by dsimp [a]; positivity
  have decay : Tendsto (fun n : ℕ ↦ (2*A)*((1/(r n)^2)*exp (-a*((n:ℝ)*(η n)^4))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (traceNetMesh_exp_tendsto_zero hη hquartic ha).const_mul (2*A)
  have interpolation : Tendsto (fun n ↦ (8*D/ℓ)*(r n/(η n)^2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (traceNetMesh_div_sq_tendsto_zero hη).const_mul (8*D/ℓ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds decay
    (.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ), hη, hzero.eventually_lt_const zero_lt_one, hD, hSM,
    traceNetMesh_eventually_pos_le_one hη hzero, interpolation.eventually_lt_const (half_pos hε)]
    with n hn hηn hη₁ hDn hMn hr herr
  obtain ⟨N,hNK,cover,card⟩ := nets (r n) hr.1 hr.2
  have bias : ε/2 + (8*D/(ℓ*(η n)^2))*r n ≤ ε := by
    rw [show (8*D/(ℓ*(η n)^2))*r n = (8*D/ℓ)*(r n/(η n)^2) by ring]
    linarith only [herr]
  have finiteTail := gaussian_smoothedRidgeTraceMatrix_finiteNet_tail (P n) (R n) (m n) (S n)
    (hS n) (hi n) (hlaw n) hn (dim n) hℓ hηn hη₁.le hDn hM hMn c i j K hk N
    (fun _ hw ↦ hNK hw) cover (ε/2) (half_pos hε).le
  have subset : {ω | ∃ z ∈ K, ε ≤ |G n z ω - ∫ w, G n z w ∂P n|} ⊆
      {ω | ∃ z ∈ K, ε/2 + (8*D/(ℓ*(η n)^2))*r n ≤ |G n z ω - ∫ w, G n z w ∂P n|} := by
    rintro ω ⟨z,hz,h⟩
    exact ⟨z,hz,bias.trans h⟩
  apply (measureReal_mono (μ := P n) subset).trans (finiteTail.trans _)
  rw [show -(ℓ/(18*π^2*D^2*M))*(n:ℝ)*(η n)^4*(ε/2)^2 = -a*((n:ℝ)*(η n)^4) by dsimp [a]; ring]
  calc
    _ ≤ (2*(A/(r n)^2))*exp (-a*((n:ℝ)*(η n)^4)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left card (by norm_num)) (exp_nonneg _)
    _ = _ := by ring

/-- The convergence holds simultaneously for both centering conventions and all four
entries, with the supremum taken over the compact set of penalty pairs. -/
theorem gaussian_smoothedTrace_uniform_concentration
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (m : ∀ n, EuclideanSpace ℝ (J n))
    (S : ∀ n, Matrix (J n) (J n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n k, HasLaw (R n k) (multivariateGaussian (m n) (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (J n)) {D M : ℝ}
    (hD : ∀ᶠ n in atTop, ((p n:ℝ)+q n)/n ≤ D) (hM : 0 < M)
    (hSM : ∀ᶠ n in atTop, Matrix.instL2OpNormedAddCommGroup.norm (S n) ≤ M)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    {η : ℕ → ℝ} (hη : ∀ᶠ n in atTop, 0 < η n) (hzero : Tendsto η atTop (𝓝 0))
    (hquartic : Tendsto (fun n : ℕ ↦ (n:ℝ)*(η n)^4 / log n) atTop atTop) :
    let G := fun n c (i j : Fin 2) (z : ℝ × ℝ) (ω : Ω n) ↦ smoothedRidgeTraceMatrix n
      (empiricalGram (ccaAnalysisRows (R n) (m n) c ω)) (dim n) z.1 z.2 (η n) i j
    let U := fun n (ω : Ω n) ↦ ⨆ c : Bool, ⨆ i : Fin 2, ⨆ j : Fin 2, ⨆ z : K,
      |G n c i j z ω - ∫ w, G n c i j z w ∂P n|
    (∀ᶠ n in atTop, AEMeasurable (U n) (P n)) ∧ TendsToZeroInProbability P U := by
  intro G U
  constructor
  · obtain ⟨ℓ,hℓ,hfloor⟩ := hK.exists_forall_le' (continuous_fst.min continuous_snd).continuousOn
      (fun z hz ↦ lt_min (hpos z hz).1 (hpos z hz).2)
    filter_upwards [eventually_gt_atTop (0:ℕ), hD, hSM, hη, hzero.eventually_lt_const zero_lt_one]
      with n hn hd hM' hηn hη₁
    exact AEMeasurable.iSup fun c ↦ AEMeasurable.iSup fun i ↦ AEMeasurable.iSup fun j ↦
      gaussian_centeredTraceSup_aemeasurable (P n) (R n) (m n) (S n) (hS n) (hi n) (hlaw n) hn
        (dim n) hℓ hηn hη₁.le hd hM hM' c i j K hK (fun z hz ↦ le_min_iff.mp (hfloor z hz))
  intro ε hε
  let bad (k : Bool × Fin 2 × Fin 2) (n : ℕ) := {ω : Ω n | ∃ z ∈ K, ε/2 ≤
    |G n k.1 k.2.1 k.2.2 z ω - ∫ w, G n k.1 k.2.1 k.2.2 z w ∂P n|}
  have total : Tendsto (fun n ↦ ∑ k, (P n).real (bad k n)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      (fun (k : Bool × Fin 2 × Fin 2) _ ↦ gaussian_smoothedTrace_entry_uniform_tail
        P R m S hS hi hlaw dim hD hM hSM hK hpos hη hzero hquartic k.1 k.2.1 k.2.2
        (ε/2) (half_pos hε))
  have tail : Tendsto (fun n ↦ (P n).real (⋃ k, bad k n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds total (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_iUnion_fintype_le _)
  have bound := ENNReal.tendsto_ofReal tail
  simp only [ofReal_measureReal (measure_ne_top _ _), ENNReal.ofReal_zero] at bound
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bound (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  intro ω hω
  let err c i j (z : K) := |G n c i j z ω - ∫ w, G n c i j z w ∂P n|
  change ε ≤ |⨆ c, ⨆ i, ⨆ j, ⨆ z, err c i j z| at hω
  have nn c i j (z : K) : 0 ≤ err c i j z := abs_nonneg _
  rw [abs_of_nonneg (Real.iSup_nonneg fun c ↦ Real.iSup_nonneg fun i ↦
    Real.iSup_nonneg fun j ↦ Real.iSup_nonneg (nn c i j))] at hω
  by_contra hn
  have small (c : Bool) (i j : Fin 2) (z : K) : err c i j z ≤ ε/2 := by
    apply le_of_not_ge
    intro hz
    exact hn (mem_iUnion.mpr ⟨(c,i,j),z.val,z.2,hz⟩)
  have hhalf := (half_pos hε).le
  exact (half_lt_self hε).not_ge (hω.trans (Real.iSup_le (fun c ↦ Real.iSup_le (fun i ↦
    Real.iSup_le (fun j ↦ Real.iSup_le (small c i j) hhalf) hhalf) hhalf) hhalf))

end Papers.arxiv_2612_50207
