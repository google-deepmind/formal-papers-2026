/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.LeadingRootTrial
public import Papers.arxiv_2612_50207.GaussianProjectionMoments
public import Papers.arxiv_2612_50207.GaussianSampleCovariance
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic

/-! # The uniform lower bound in the strong-signal lemma of Appendix B -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory ProbabilityTheory Matrix WithLp Set
open scoped Topology RealInnerProductSpace

variable {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]

/-- A property holds eventually in this filter when the outer probability of
failure tends to zero. The sample spaces may vary with n. -/
private def highProbability (P : ∀ n, Measure (W n)) : Filter (Σ n, W n) where
  sets := {s | Tendsto (fun n ↦ P n {ω | (⟨n,ω⟩ : Σ n, W n) ∉ s}) atTop (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := by
    intro s t hs hst
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ ↦ zero_le) (fun _ ↦ measure_mono fun _ hw hs' ↦ hw (hst hs'))
  inter_sets := by
    intro s t hs ht
    have h := hs.add ht
    rw [zero_add] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    intro n
    exact (measure_mono (fun _ hw ↦ not_and_or.mp hw)).trans (measure_union_le _ _)

private theorem size_tendsto (P : ∀ n, Measure (W n)) :
    Tendsto Sigma.fst (highProbability P) atTop := by
  apply tendsto_atTop.2
  intro k
  change Tendsto _ atTop (𝓝 0)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  simp [hn]

private theorem iid_mean_tendsto (P : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (P n)]
    (Y : ∀ n, Fin n → W n → ℝ) (ν : Measure ℝ) (h₂ : MemLp id 2 ν)
    (hi : ∀ n, iIndepFun (Y n) (P n)) (hl : ∀ n i, HasLaw (Y n i) ν (P n)) :
    Tendsto (fun z : Σ n, W n ↦ (z.1 : ℝ)⁻¹ * ∑ i, Y z.1 i z.2)
      (highProbability P) (𝓝 (∫ t, t ∂ν)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  change Tendsto _ atTop (𝓝 0)
  have ht := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat
    (variance id ν / ε^2))
  rw [ENNReal.ofReal_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ ↦ zero_le)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let F := fun ω ↦ (n : ℝ)⁻¹ * ∑ i, Y n i ω
  have hY (i : Fin n) := (hl n i).memLp h₂
  have hF : MemLp F 2 (P n) := (memLp_finsetSum Finset.univ (fun i _ ↦ hY i)).const_mul _
  have hm : (∫ ω, F ω ∂P n) = ∫ t, t ∂ν := by
    simp only [F, integral_const_mul, integral_finsetSum _ (fun i _ ↦ (hY i).integrable (by norm_num)),
      (hl n _).integral_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hv : variance F (P n) = variance id ν / n := by
    rw [show F = fun ω ↦ (n : ℝ)⁻¹ * (∑ i, Y n i) ω by ext; simp [F], variance_const_mul,
      IndepFun.variance_sum (fun i _ ↦ hY i) (fun i _ j _ hij ↦ (hi n).indepFun hij)]
    simp only [(hl n _).variance_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have h := meas_ge_le_variance_div_sq hF hε
  rw [hm, hv, div_right_comm] at h
  simpa only [Real.dist_eq, not_lt] using h

variable {J : ℕ → Type*} [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
local notation "E" n => EuclideanSpace ℝ (J n)

private theorem gaussian_projection_law {d : Type*} [Fintype d] [DecidableEq d]
    {S : Matrix d d ℝ} (hS : S.PosSemidef) (u : EuclideanSpace ℝ d) :
    HasLaw (fun z ↦ ⟪u,z⟫) (gaussianReal 0 (u ⬝ᵥ (S *ᵥ u)).toNNReal)
      (multivariateGaussian 0 S) := by
  let L : StrongDual ℝ (EuclideanSpace ℝ d) := innerSL ℝ u
  let μ := multivariateGaussian 0 S
  have hm : μ[L] = 0 := by rw [L.integral_comp_id_comm IsGaussian.integrable_id]; simp [μ]
  have hvar : Var[L; μ] = u ⬝ᵥ (S *ᵥ u) :=
    (covarianceBilin_self (μ := μ) IsGaussian.memLp_two_id u).symm.trans
      (covarianceBilin_multivariateGaussian hS u u)
  exact ⟨L.continuous.aemeasurable, by change μ.map L = _; rw [IsGaussian.map_eq_gaussianReal L, hm, hvar]⟩

private theorem gaussian_scalar_moments
    (P : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (P n)]
    (Y : ∀ n, Fin n → W n → ℝ) (v : NNReal) (hI : ∀ n, iIndepFun (Y n) (P n))
    (hY : ∀ n i, HasLaw (Y n i) (gaussianReal 0 v) (P n)) :
    Tendsto (fun z : Σ n, W n ↦ (z.1 : ℝ)⁻¹ * ∑ i, Y z.1 i z.2)
      (highProbability P) (𝓝 0) ∧
    Tendsto (fun z : Σ n, W n ↦ (z.1 : ℝ)⁻¹ * ∑ i, (Y z.1 i z.2)^2)
      (highProbability P) (𝓝 (v : ℝ)) := by
  let ν := gaussianReal 0 v
  constructor
  · simpa [ν] using iid_mean_tendsto P Y ν (memLp_id_gaussianReal 2) hI hY
  let f := fun t : ℝ ↦ t^2
  have hf : HasLaw f (ν.map f) ν := hasLaw_map (by dsimp [f]; fun_prop)
  have h₂ : MemLp f 2 ν := by
    apply (memLp_two_iff_integrable_sq (by dsimp [f]; fun_prop)).2
    have h := integrable_pow_of_mem_interior_integrableExpSet
      (μ := ν) (X := fun t : ℝ ↦ t) (by simp [ν]) 4
    simpa [f, ← pow_mul] using h
  have hf₂ : MemLp id 2 (ν.map f) := by
    rwa [memLp_map_measure_iff (by fun_prop) hf.aemeasurable]
  have hmean : (∫ t, t ∂(ν.map f)) = v := by
    have h := variance_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral aemeasurable_id] at h
    rw [← hf.integral_eq]
    simpa [f, ν] using h
  have hI₂ n : iIndepFun (fun i ω ↦ f (Y n i ω)) (P n) :=
    (hI n).comp (fun _ ↦ f) (fun _ ↦ by dsimp [f]; fun_prop)
  have hY₂ n i : HasLaw (fun ω ↦ f (Y n i ω)) (ν.map f) (P n) := hf.fun_comp (hY n i)
  exact hmean ▸ iid_mean_tendsto P (fun n i ω ↦ f (Y n i ω)) (ν.map f) hf₂ hI₂ hY₂

private theorem projected_scalar_moments
    (P : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → W n → E n) (S : ∀ n, Matrix (J n) (J n) ℝ)
    (hS : ∀ n, (S n).PosSemidef) (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (u : ∀ n, E n) {v : ℝ} (hv : ∀ n, u n ⬝ᵥ (S n *ᵥ u n) = v) :
    let Y := fun n i ω ↦ ⟪u n, R n i ω⟫
    Tendsto (fun z : Σ n, W n ↦ (z.1 : ℝ)⁻¹ * ∑ i, Y z.1 i z.2)
      (highProbability P) (𝓝 0) ∧
    Tendsto (fun z : Σ n, W n ↦ (z.1 : ℝ)⁻¹ * ∑ i, (Y z.1 i z.2)^2)
      (highProbability P) (𝓝 v) := by
  intro Y
  have hv₀ : 0 ≤ v := by
    rw [← hv 0]
    simpa only [star_trivial] using (hS 0).dotProduct_mulVec_nonneg (ofLp (u 0))
  have hY n i : HasLaw (Y n i) (gaussianReal 0 v.toNNReal) (P n) := by
    have h := gaussian_projection_law (hS n) (u n)
    rw [hv n] at h
    exact h.fun_comp (hl n i)
  have hI n : iIndepFun (Y n) (P n) := (hi n).comp (fun _ t ↦ ⟪u n,t⟫) (fun _ ↦ by fun_prop)
  simpa only [Real.coe_toNNReal v hv₀] using gaussian_scalar_moments P Y v.toNNReal hI hY

private theorem projection_gram {n : ℕ} {d : Type*} [Fintype d]
    (Z : Matrix (Fin n) d ℝ) (u : d → ℝ) :
    u ⬝ᵥ (empiricalGram Z *ᵥ u) = (n : ℝ)⁻¹ * ∑ i, ((Z *ᵥ u) i)^2 := by
  rw [empiricalGram, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec,
    dotProduct_transpose_mulVec]
  simp only [dotProduct, sq]

private theorem centered_projection_gram {n : ℕ} {d : Type*} [Fintype d]
    (Z : Matrix (Fin n) d ℝ) (u : d → ℝ) :
    u ⬝ᵥ (empiricalGram (sampleCenter n * Z) *ᵥ u) =
      u ⬝ᵥ (empiricalGram Z *ᵥ u) - ((n : ℝ)⁻¹ * ∑ i, (Z *ᵥ u) i)^2 := by
  rw [projection_gram, projection_gram, ← mulVec_mulVec]
  let s := Z *ᵥ u
  let m := (n : ℝ)⁻¹ * ∑ i, s i
  have hc i : (sampleCenter n *ᵥ s) i = s i - m := by
    rw [sampleCenter, sub_mulVec, one_mulVec, smul_mulVec]
    simp [m, mulVec, dotProduct]
  change (n : ℝ)⁻¹ * ∑ i, ((sampleCenter n *ᵥ s) i)^2 = (n : ℝ)⁻¹ * ∑ i, (s i)^2 - m^2
  simp_rw [hc, sub_sq]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases h : (n : ℝ) = 0
  · simp [h, m]
  · dsimp [m]
    field_simp
    ring

private theorem projection_gram_tendsto
    (P : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → W n → E n) (S : ∀ n, Matrix (J n) (J n) ℝ)
    (hS : ∀ n, (S n).PosSemidef) (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (u : ∀ n, J n → ℝ) {v : ℝ} (hv : ∀ n, u n ⬝ᵥ (S n *ᵥ u n) = v)
    (center : Bool) :
    Tendsto (fun z : Σ n, W n ↦
      let Z := rowData (R z.1) z.2
      u z.1 ⬝ᵥ (empiricalGram (if center then sampleCenter z.1 * Z else Z) *ᵥ u z.1))
      (highProbability P) (𝓝 v) := by
  obtain ⟨hm, hs⟩ := projected_scalar_moments P R S hS hi hl (fun n ↦ toLp 2 (u n)) hv
  have h n i ω : ⟪toLp 2 (u n), R n i ω⟫ = (rowData (R n) ω *ᵥ u n) i := by
    simp [PiLp.inner_apply, RCLike.inner_apply, mulVec, rowData, dotProduct]
  simp_rw [h] at hm hs
  cases center
  · simpa only [Bool.false_eq_true, ite_false, projection_gram] using hs
  · simp only [ite_true, centered_projection_gram]
    simp only [projection_gram]
    simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using hs.sub (hm.pow 2)

private theorem polarize {d : Type*} [Fintype d] (S : Matrix d d ℝ) (hS : S.PosSemidef)
    (u v : d → ℝ) :
    (u+v) ⬝ᵥ (S *ᵥ (u+v)) = u ⬝ᵥ (S *ᵥ u) + v ⬝ᵥ (S *ᵥ v) + 2*(u ⬝ᵥ (S *ᵥ v)) := by
  have ht : Sᵀ = S := by simpa only [conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  have he := dotProduct_transpose_mulVec S u v
  rw [ht] at he
  simp only [mulVec_add, add_dotProduct, dotProduct_add]
  linarith only [he]

private theorem projection_blocks {p q : ℕ} (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
    (a : Fin p → ℝ) (b : Fin q → ℝ) :
    let u := Sum.elim a (0 : Fin q → ℝ)
    let v := Sum.elim (0 : Fin p → ℝ) b
    u ⬝ᵥ (S *ᵥ u) = a ⬝ᵥ (S.toBlocks₁₁ *ᵥ a) ∧
    v ⬝ᵥ (S *ᵥ v) = b ⬝ᵥ (S.toBlocks₂₂ *ᵥ b) ∧
    u ⬝ᵥ (S *ᵥ v) = a ⬝ᵥ (S.toBlocks₁₂ *ᵥ b) := by
  dsimp only
  generalize he : S.toBlocks₁₁ = A
  generalize hf : S.toBlocks₂₂ = D
  generalize hg : S.toBlocks₁₂ = B
  rw [← fromBlocks_toBlocks S, he, hf, hg]
  simp [fromBlocks_mulVec]

variable {p q : ℕ → ℕ}
local notation "I" n => Fin (p n) ⊕ Fin (q n)

/-- For every threshold below b₀, the probability that either infimum over K
falls below it tends to zero. R denotes the observations after subtracting
their population mean. For sample centering the original rows are R + m.
Both covariance matrices use divisor n. -/
theorem gaussian_uniform_leadingRidgeRoot_lower_bound
    (P : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → W n → EuclideanSpace ℝ (I n))
    (m : ∀ n, EuclideanSpace ℝ (I n)) (S : ∀ n, Matrix (I n) (I n) ℝ)
    (hS : ∀ n, (S n).PosSemidef) (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (I n))
    (a : ∀ n, Fin (p n) → ℝ) (b : ∀ n, Fin (q n) → ℝ)
    {ρ hx hy cx cy : ℝ} (hρ : 0 ≤ ρ)
    (hxx : ∀ n, a n ⬝ᵥ ((S n).toBlocks₁₁ *ᵥ a n) = 1)
    (hyy : ∀ n, b n ⬝ᵥ ((S n).toBlocks₂₂ *ᵥ b n) = 1)
    (hxy : ∀ n, a n ⬝ᵥ ((S n).toBlocks₁₂ *ᵥ b n) = ρ)
    (ha : Tendsto (fun n ↦ ‖toLp 2 (a n)‖^2) atTop (𝓝 hx))
    (hb : Tendsto (fun n ↦ ‖toLp 2 (b n)‖^2) atTop (𝓝 hy))
    (K : Set (ℝ × ℝ)) (hK : K.Nonempty)
    (hc : ∀ k ∈ K, 0 < k.1 ∧ 0 < k.2 ∧ k.1 ≤ cx ∧ k.2 ≤ cy)
    {t : ℝ} (ht : t < ρ / Real.sqrt ((1+cx*hx)*(1+cy*hy))) :
    Tendsto (fun n ↦ P n {ω |
      let Z := rowData (R n) ω
      let Zc := sampleCenter n * rowData (fun i η ↦ R n i η + m n) ω
      let root := fun (D : Matrix (Fin n) (I n) ℝ) (k : K) ↦
        selectedRidgeRoot k.val.1 k.val.2 ((0 : Fin 2).castLE (dim n)) (empiricalGram D)
      (⨅ k : K, root Z k) < t ∨ (⨅ k : K, root Zc k) < t}) atTop (𝓝 0) := by
  classical
  let _ : Nonempty K := hK.to_subtype
  obtain ⟨k₀,h₀⟩ := hK
  have hcx := (hc k₀ h₀).1.trans_le (hc k₀ h₀).2.2.1
  have hcy := (hc k₀ h₀).2.1.trans_le (hc k₀ h₀).2.2.2
  have hx₀ : 0 ≤ hx := ge_of_tendsto' ha (fun _ ↦ sq_nonneg _)
  have hy₀ : 0 ≤ hy := ge_of_tendsto' hb (fun _ ↦ sq_nonneg _)
  have px : 0 < 1+cx*hx := by positivity
  have py : 0 < 1+cy*hy := by positivity
  let f := highProbability P
  let Z (c : Bool) (z : Σ n, W n) := if c then sampleCenter z.1 * rowData (R z.1) z.2
    else rowData (R z.1) z.2
  let G (c : Bool) (z : Σ n, W n) := empiricalGram (Z c z)
  let u n := Sum.elim (a n) (0 : Fin (q n) → ℝ)
  let v n := Sum.elim (0 : Fin (p n) → ℝ) (b n)
  have hU n := (projection_blocks (S n) (a n) (b n)).1.trans (hxx n)
  have hV n := (projection_blocks (S n) (a n) (b n)).2.1.trans (hyy n)
  have hUV n := (projection_blocks (S n) (a n) (b n)).2.2.trans (hxy n)
  have hsum n : (u n+v n) ⬝ᵥ (S n *ᵥ (u n+v n)) = 1+1+2*ρ := by
    rw [polarize _ (hS n), hU, hV, hUV]
  have ha' := ha.comp (size_tendsto P)
  have hb' := hb.comp (size_tendsto P)
  let root (c : Bool) (z : Σ n, W n) (k : K) :=
    selectedRidgeRoot k.val.1 k.val.2 ((0 : Fin 2).castLE (dim z.1)) (G c z)
  have good (c : Bool) : ∀ᶠ z in f, t ≤ ⨅ k : K, root c z k := by
    let X (z : Σ n, W n) := a z.1 ⬝ᵥ ((G c z).toBlocks₁₁ *ᵥ a z.1)
    let Y (z : Σ n, W n) := b z.1 ⬝ᵥ ((G c z).toBlocks₂₂ *ᵥ b z.1)
    let T (z : Σ n, W n) := a z.1 ⬝ᵥ ((G c z).toBlocks₁₂ *ᵥ b z.1)
    have hblocks z := projection_blocks (G c z) (a z.1) (b z.1)
    have hu := projection_gram_tendsto P R S hS hi hl u hU c
    have hv := projection_gram_tendsto P R S hS hi hl v hV c
    have hs := projection_gram_tendsto P R S hS hi hl (fun n ↦ u n + v n) hsum c
    have hX : Tendsto X f (𝓝 1) := hu.congr (fun z ↦ (hblocks z).1)
    have hY : Tendsto Y f (𝓝 1) := hv.congr (fun z ↦ (hblocks z).2.1)
    have hT : Tendsto T f (𝓝 ρ) := by
      have hh := (((hs.sub hX).sub hY).div_const 2)
      rw [show (1+1+2*ρ-1-1)/2 = ρ by ring] at hh
      apply hh.congr
      intro z
      change (((u z.1+v z.1) ⬝ᵥ (G c z *ᵥ (u z.1+v z.1)) - X z) - Y z) / 2 = T z
      rw [polarize _ (empiricalGram_posSemidef _), (hblocks z).1, (hblocks z).2.1, (hblocks z).2.2]
      dsimp only [X,Y,T]
      ring
    have hratio := hT.abs.div (((hX.add (ha'.const_mul cx)).sqrt).mul
      ((hY.add (hb'.const_mul cy)).sqrt)) (mul_pos (Real.sqrt_pos.2 px) (Real.sqrt_pos.2 py)).ne'
    rw [abs_of_nonneg hρ, ← Real.sqrt_mul px.le] at hratio
    filter_upwards [hratio.eventually (lt_mem_nhds ht)] with z hz
    apply le_ciInf
    intro k
    have an : a z.1 ≠ 0 := by intro e; simpa [e] using hxx z.1
    have bn : b z.1 ≠ 0 := by intro e; simpa [e] using hyy z.1
    exact hz.le.trans (cappedTrialObjective_le_leadingRidgeRoot _ (empiricalGram_posSemidef _)
      (dim z.1) (hc _ k.property).1 (hc _ k.property).2.1
      (hc _ k.property).2.2.1 (hc _ k.property).2.2.2 an bn)
  have hgood : ∀ᶠ z : Σ n, W n in f, ¬ ((⨅ k, root false z k) < t ∨
      (⨅ k, root true z k) < t) := by
    filter_upwards [good false, good true] with z hz hc'
    exact not_or.mpr ⟨not_lt.mpr hz, not_lt.mpr hc'⟩
  change Tendsto (fun n ↦ P n {ω | ¬ ¬ _}) atTop (𝓝 0) at hgood
  simp only [not_not] at hgood
  apply hgood.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  congr 1
  ext ω
  have he : sampleCenter n * rowData (fun i η ↦ R n i η + m n) ω =
      sampleCenter n * rowData (R n) ω := sampleCenter_add_mean hn _ _
  simp only [Set.mem_ofPred_eq, he]
  rfl

end Papers.arxiv_2612_50207
