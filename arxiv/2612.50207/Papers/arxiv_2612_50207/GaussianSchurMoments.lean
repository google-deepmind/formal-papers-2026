/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianProjectionMoments
public import Papers.arxiv_2612_50207.SchurRootProbability
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic

/-! # Gaussian fluctuations of the signal Schur complement

The effective kernel is fixed after conditioning on the independent bulk.
Diagonalizing its symmetric part reduces each signal entry to a weighted
sum of independent squared standard normal variables. -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem std_normal_square :
    let γ := gaussianReal 0 1
    MemLp (fun x : ℝ ↦ x^2) 2 γ ∧
    (∫ x : ℝ, x^2 ∂γ) = 1 ∧ Var[fun x : ℝ ↦ x^2; γ] = 2 := by
  intro γ
  have h₄ : Integrable (fun x : ℝ ↦ x^4) γ :=
    integrable_pow_of_mem_interior_integrableExpSet (X := fun t : ℝ ↦ t) (by simp [γ]) 4
  have h₂ : MemLp (fun x : ℝ ↦ x^2) 2 γ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (by simpa [← pow_mul] using h₄)
  have hv := variance_eq_sub (IsGaussian.memLp_two_id (μ := γ))
  have hmean : (∫ x : ℝ, x^2 ∂γ) = 1 := by
    simpa [γ, variance_id_gaussianReal, integral_id_gaussianReal] using hv.symm
  refine ⟨h₂,hmean,?_⟩
  rw [variance_eq_sub h₂]
  simp only [Pi.pow_apply, ← pow_mul, hmean]
  norm_num [γ, gaussianReal_fourth_moment]

/-- A real quadratic form on the Euclidean sample space. -/
noncomputable def gaussianQuad (A : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  ⟪z, toEuclideanCLM (𝕜 := ℝ) A z⟫

private theorem quad_eigen_coordinates {A : Matrix ι ι ℝ} (h : A.IsHermitian) (x : ι → ℝ) :
    gaussianQuad A (∑ i, x i • h.eigenvectorBasis i) = ∑ i, h.eigenvalues i * (x i)^2 := by
  let b := h.eigenvectorBasis
  have he (i : ι) : toEuclideanCLM (𝕜 := ℝ) A (b i) = h.eigenvalues i • b i := by
    exact WithLp.ofLp_injective (p := 2) (h.mulVec_eigenvectorBasis i)
  change gaussianQuad A (∑ i, x i • b i) = _
  simp only [gaussianQuad, map_sum, map_smul, he, inner_sum, real_inner_smul_right,
    b.orthonormal.inner_left_fintype, conj_trivial]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Exact mean and variance of a symmetric Gaussian quadratic form. -/
theorem gaussianQuad_symmetric_moments {A : Matrix ι ι ℝ} (h : A.IsHermitian) :
    let μ := stdGaussian (EuclideanSpace ℝ ι)
    MemLp (gaussianQuad A) 2 μ ∧ (∫ z, gaussianQuad A z ∂μ) = A.trace ∧
    Var[gaussianQuad A; μ] = 2 * ∑ i, (h.eigenvalues i)^2 := by
  intro μ
  let γ := gaussianReal 0 1
  let π := Measure.pi (fun _ : ι ↦ γ)
  let b := h.eigenvectorBasis
  let F := fun x : ι → ℝ ↦ ∑ i, x i • b i
  let w := h.eigenvalues
  let f := fun i (x : ℝ) ↦ w i*x^2
  have hF : Measurable F := by unfold F; fun_prop
  have hq : Measurable (gaussianQuad A) := by unfold gaussianQuad; fun_prop
  have hm : μ = π.map F := stdGaussian_eq_map_pi_orthonormalBasis b
  have hc : gaussianQuad A ∘ F = ∑ i, fun x : ι → ℝ ↦ f i (x i) := by
    funext x
    simpa [f, w, b, F, Finset.sum_apply] using quad_eigen_coordinates h x
  obtain ⟨h₂,h₁,hv⟩ := std_normal_square
  have hf (i) : MemLp (f i) 2 γ := h₂.const_mul _
  constructor
  · rw [hm, memLp_map_measure_iff hq.aestronglyMeasurable hF.aemeasurable, hc]
    exact memLp_finsetSum' _ (fun i _ ↦ (hf i).comp_measurePreserving (measurePreserving_eval _ i))
  constructor
  · rw [hm, integral_map hF.aemeasurable hq.aestronglyMeasurable]
    change (∫ x, (gaussianQuad A ∘ F) x ∂π) = _
    simp only [hc, Finset.sum_apply]
    rw [integral_finsetSum]
    · rw [h.trace_eq_sum_eigenvalues]
      apply Finset.sum_congr rfl
      intro i _
      have hp := measurePreserving_eval (fun _ : ι ↦ γ) i
      change (∫ x, (f i ∘ fun z : ι → ℝ ↦ z i) x ∂π) = _
      rw [hp.hasLaw.integral_comp (hf i).aestronglyMeasurable]
      simp [f, γ, integral_const_mul, h₁, w]
    · intro i _
      exact ((hf i).comp_measurePreserving (measurePreserving_eval _ i)).integrable (by norm_num)
  · rw [hm, variance_map hq.aemeasurable hF.aemeasurable, hc, variance_sum_pi hf,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change Var[fun x : ℝ ↦ w i * (fun t : ℝ ↦ t^2) x; γ] = _
    rw [variance_const_mul, hv, mul_comm]

private theorem norm_transpose_real {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : Matrix ι κ ℝ) : ‖Tᵀ‖ = ‖T‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using T.l2_opNorm_conjTranspose

/-- A kernel may be nonsymmetric, as happens for the cross block of the Schur complement. -/
theorem gaussianQuad_moments (A : Matrix ι ι ℝ) :
    let μ := stdGaussian (EuclideanSpace ℝ ι)
    MemLp (gaussianQuad A) 2 μ ∧ (∫ z, gaussianQuad A z ∂μ) = A.trace ∧
    Var[gaussianQuad A; μ] ≤ 2 * Fintype.card ι * ‖A‖^2 := by
  intro μ
  let T := (1/2 : ℝ) • (A + Aᵀ)
  have hT : T.IsHermitian := by
    simp [Matrix.IsHermitian, T, Matrix.conjTranspose_eq_transpose_of_trivial, add_comm]
  have he : gaussianQuad A = gaussianQuad T := by
    funext z
    simp only [gaussianQuad, inner_toEuclideanCLM, T, smul_mulVec, dotProduct_smul,
      add_mulVec, dotProduct_add, dotProduct_transpose_mulVec, smul_eq_mul]
    ring
  have htr : T.trace = A.trace := by simp [T, trace_smul, trace_add]; ring
  have hnorm : ‖T‖ ≤ ‖A‖ := by
    have ht := norm_add_le A Aᵀ
    rw [norm_transpose_real] at ht
    rw [show ‖T‖ = |(1/2 : ℝ)| * ‖A+Aᵀ‖ by rw [← Real.norm_eq_abs, ← norm_smul]]
    rw [abs_of_nonneg (by norm_num)]
    linarith
  obtain ⟨hl,hm,hv⟩ := gaussianQuad_symmetric_moments hT
  rw [he]
  refine ⟨hl, hm.trans htr, hv.le.trans ?_⟩
  calc
    2 * ∑ i, (hT.eigenvalues i)^2 ≤ 2 * ∑ _i : ι, ‖A‖^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro i _
      let : Nonempty ι := ⟨i⟩
      have hh : |hT.eigenvalues i| ≤ ‖A‖ :=
        (spectrum.norm_le_norm_of_mem (hT.eigenvalues_mem_spectrum_real i)).trans hnorm
      exact sq_le_sq' (abs_le.mp hh).1 (abs_le.mp hh).2
    _ = _ := by simp; ring

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The normalized signal entry with sample divisor n. The two signal vectors are
linear images of the same standard normal innovation. -/
noncomputable def signalEntry (n : ℕ) (L R : Matrix ι κ ℝ)
    (K : Matrix ι ι ℝ) (z : EuclideanSpace ℝ κ) : ℝ :=
  (n : ℝ)⁻¹ * ((L *ᵥ z) ⬝ᵥ (K *ᵥ (R *ᵥ z)))

omit [DecidableEq ι] in
private theorem signalEntry_as_quad (n : ℕ) (L R : Matrix ι κ ℝ) (K : Matrix ι ι ℝ) :
    signalEntry n L R K = fun z ↦ (n : ℝ)⁻¹ * gaussianQuad (Lᵀ*K*R) z := by
  funext z
  simp only [signalEntry, gaussianQuad, inner_toEuclideanCLM, ← Matrix.mulVec_mulVec,
    dotProduct_transpose_mulVec]
  rw [dotProduct_comm]

/-- Conditional on the bulk, a signal entry has a trace mean and a variance bound
uniform over all kernels with bounded operator norm. -/
theorem signalEntry_frozen_moments (n : ℕ) (L R : Matrix ι κ ℝ) (K : Matrix ι ι ℝ)
    {c : ℝ} (hc : R * Lᵀ = c • 1) (hL : ‖L‖ ≤ 1) (hR : ‖R‖ ≤ 1) :
    let μ := stdGaussian (EuclideanSpace ℝ κ)
    MemLp (signalEntry n L R K) 2 μ ∧
    (∫ z, signalEntry n L R K z ∂μ) = c * K.trace / n ∧
    Var[signalEntry n L R K; μ] ≤ 2 * Fintype.card κ * ‖K‖^2 / (n:ℝ)^2 := by
  intro μ
  obtain ⟨h₂,hm,hv⟩ := gaussianQuad_moments (Lᵀ*K*R)
  have ht : (Lᵀ*K*R).trace = c * K.trace := by
    rw [trace_mul_cycle, hc, smul_mul_assoc, one_mul, trace_smul, smul_eq_mul]
  have hnorm : ‖Lᵀ*K*R‖ ≤ ‖K‖ := calc
    _ ≤ ‖Lᵀ*K‖*‖R‖ := l2_opNorm_mul _ _
    _ ≤ ‖Lᵀ*K‖*1 := by gcongr
    _ ≤ ‖Lᵀ‖*‖K‖ := by simpa using l2_opNorm_mul Lᵀ K
    _ ≤ 1*‖K‖ := by rw [norm_transpose_real]; gcongr
    _ = _ := one_mul _
  rw [signalEntry_as_quad]
  refine ⟨h₂.const_mul _, ?_, ?_⟩
  · rw [integral_const_mul, hm, ht, div_eq_inv_mul]
  · rw [variance_const_mul, inv_pow, div_eq_inv_mul]
    gcongr
    exact hv.trans (by gcongr)

/-- Two standard signal columns with rowwise correlation ρ, constructed from
two independent standard normal columns. -/
noncomputable def sphericalSignalMap (ι : Type*) [DecidableEq ι]
    (ρ : ℝ) (i : Fin 2) : Matrix ι (ι ⊕ ι) ℝ :=
  ![fromCols 1 0, fromCols (ρ • 1) (Real.sqrt (1-ρ^2) • 1)] i

private theorem signalMap_gram (ρ : ℝ) (hρ : |ρ| ≤ 1) (i j : Fin 2) :
    sphericalSignalMap ι ρ j * (sphericalSignalMap ι ρ i)ᵀ =
      (if i=j then 1 else ρ) • 1 := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one ρ).2 hρ))
  fin_cases i <;> fin_cases j <;>
    simp [sphericalSignalMap, transpose_fromCols, fromCols_mul_fromRows,
      smul_smul, ← add_smul]
  rw [← sq, ← sq, hs]; simp

private theorem signalMap_norm (ρ : ℝ) (hρ : |ρ| ≤ 1) (i : Fin 2) :
    ‖sphericalSignalMap ι ρ i‖ ≤ 1 := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hempty => simp [Subsingleton.elim (sphericalSignalMap ι ρ i) 0]
  | inr hne =>
    let A := sphericalSignalMap ι ρ i
    have h := l2_opNorm_conjTranspose_mul_self Aᵀ
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_transpose,
      norm_transpose_real] at h
    have hg : A*Aᵀ = 1 := by simpa [A] using signalMap_gram (ι := ι) ρ hρ i i
    rw [hg, norm_one] at h
    nlinarith [norm_nonneg A]

/-- At fixed bulk, both diagonal Schur entries have normalized trace means.
For either cross entry the trace is multiplied by the population correlation.
The same finite bound applies to all four entries, with r independent rows
and the original divisor n (including r = n−1). -/
theorem sphericalSignalEntry_moments {r n : ℕ} (hr : r ≤ n)
    (ρ : ℝ) (hρ : |ρ| ≤ 1) (i j : Fin 2) (K : Matrix (Fin r) (Fin r) ℝ) :
    let L := sphericalSignalMap (Fin r) ρ
    let X := signalEntry n (L i) (L j) K
    let μ := stdGaussian (EuclideanSpace ℝ (Fin r ⊕ Fin r))
    MemLp X 2 μ ∧ (∫ z, X z ∂μ) = (if i=j then 1 else ρ)*K.trace/n ∧
    Var[X; μ] ≤ 4 * ‖K‖^2 / n := by
  intro L X μ
  obtain ⟨h₂,hm,hv⟩ := signalEntry_frozen_moments n (L i) (L j) K
    (signalMap_gram ρ hρ i j) (signalMap_norm ρ hρ i) (signalMap_norm ρ hρ j)
  refine ⟨h₂,hm,hv.trans ?_⟩
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hr' : (r:ℝ) ≤ n := by exact_mod_cast hr
    rw [div_le_div_iff₀ (sq_pos_of_pos hn') hn']
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hr') (sq_nonneg ‖K‖)) hn'.le]

open Classical in
/-- Restoring the signal columns gives the effective observation-space kernel.
The columns of D and Z already include their sample scaling. -/
theorem signalSchurComplement_of_design {s b : Type*} [Fintype s] [Fintype b]
    (E : Matrix s s ℝ) (D : Matrix s (Fin 2) ℝ) (Z : Matrix s b ℝ)
    (J : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix b b ℝ) :
    signalSchurComplement (fromBlocks (J+Dᵀ*E*D) (Dᵀ*E*Z) (Zᵀ*E*D) B) =
      J + Dᵀ * (E-E*Z*B⁻¹*Zᵀ*E) * D := by
  classical
  change (J+Dᵀ*E*D) - (Dᵀ*E*Z)*B⁻¹*(Zᵀ*E*D) = _
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, add_sub_assoc]

/-- Chebyshev bound on any measurable bulk event where the effective block is bounded.
Independence is required between the bulk and the innovations; the two signal
columns themselves may be correlated. -/
theorem sphericalSignalEntry_independent_tail {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] (P : Measure Ω) [IsProbabilityMeasure P] {r n : ℕ} (hr : r ≤ n)
    (ρ : ℝ) (hρ : |ρ| ≤ 1) (i j : Fin 2) (Y : Ω → β)
    (z : Ω → EuclideanSpace ℝ (Fin r ⊕ Fin r)) (hY : AEMeasurable Y P)
    (hz : HasLaw z (stdGaussian _) P) (hi : IndepFun Y z P)
    (K : β → Matrix (Fin r) (Fin r) ℝ) (hK : Measurable K)
    {G : Set β} (hG : MeasurableSet G) {C ε : ℝ} (hC : ∀ b ∈ G, ‖K b‖ ≤ C) (hε : 0 < ε) :
    let L := sphericalSignalMap (Fin r) ρ
    let c := if i=j then 1 else ρ
    P {ω | Y ω ∈ G ∧ ε ≤ |signalEntry n (L i) (L j) (K (Y ω)) (z ω) - c*(K (Y ω)).trace/n|} ≤
      ENNReal.ofReal (4*C^2/n/ε^2) * P (Y ⁻¹' G) := by
  intro L c
  let γ := stdGaussian (EuclideanSpace ℝ (Fin r ⊕ Fin r))
  let ν := P.map Y
  let bad : Set (β × EuclideanSpace ℝ (Fin r ⊕ Fin r)) :=
    {a | a.1 ∈ G ∧ ε ≤ |signalEntry n (L i) (L j) (K a.1) a.2 - c*(K a.1).trace/n|}
  have hb : MeasurableSet bad := by
    simp only [bad, Set.ofPred_and]
    apply (hG.preimage measurable_fst).inter
    apply measurableSet_le (f := fun _ ↦ ε)
      (g := fun a : β × EuclideanSpace ℝ (Fin r ⊕ Fin r) ↦
        |signalEntry n (L i) (L j) (K a.1) a.2 - c*(K a.1).trace/n|) measurable_const
    simp only [signalEntry, Matrix.mulVec, dotProduct, trace, diag]
    fun_prop
  have hpair := hY.prodMk hz.aemeasurable
  have hp : P.map (fun ω ↦ (Y ω, z ω)) = ν.prod γ := by
    rw [hi.map_prod_eq_prod_map_map hY hz.aemeasurable, hz.map_eq]
  change P ((fun ω ↦ (Y ω, z ω)) ⁻¹' bad) ≤ _
  rw [← Measure.map_apply_of_aemeasurable hpair hb, hp, Measure.prod_apply hb,
    ← Measure.map_apply_of_aemeasurable hY hG]
  calc
    _ ≤ ∫⁻ b, G.indicator (fun _ ↦ ENNReal.ofReal (4*C^2/n/ε^2)) b ∂ν := by
      apply lintegral_mono
      intro b
      by_cases h : b ∈ G
      · rw [Set.indicator_of_mem h]
        obtain ⟨h₂, hm, hv⟩ := sphericalSignalEntry_moments hr ρ hρ i j (K b)
        have ht := meas_ge_le_variance_div_sq h₂ hε
        rw [hm] at ht
        simp only [bad, Set.preimage_ofPred_eq, h, true_and]
        refine ht.trans (ENNReal.ofReal_le_ofReal ?_)
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        refine hv.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC b h) 2) (by norm_num)
      · simp [bad, h]
    _ = _ := by rw [lintegral_indicator hG, lintegral_const]; simp [ν]

/-- An effective block is a contraction of the full observation-space kernel. -/
theorem spherical_effective_block_norm (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (i j : Fin 2) :
    let P := sphericalSignalMap ι 0
    ‖P i * A * (P j)ᵀ‖ ≤ ‖A‖ := by
  intro P
  have hp (k) : ‖P k‖ ≤ 1 := signalMap_norm 0 (by norm_num) k
  calc
    _ ≤ ‖P i * A‖ * ‖(P j)ᵀ‖ := l2_opNorm_mul _ _
    _ ≤ ‖P i * A‖ * 1 := by rw [norm_transpose_real]; gcongr; exact hp _
    _ ≤ ‖P i‖ * ‖A‖ := by simpa using l2_opNorm_mul (P i) A
    _ ≤ 1*‖A‖ := by gcongr; exact hp _
    _ = _ := one_mul _

/-- Deterministic control of the effective kernel by the design and the bulk inverse. -/
theorem effective_kernel_norm_le {b : Type*} [Fintype b] [DecidableEq b]
    (E : Matrix ι ι ℝ) (Z : Matrix ι b ℝ) (B : Matrix b b ℝ) :
    ‖E - E*Z*B⁻¹*Zᵀ*E‖ ≤ ‖E‖ + ‖E‖*‖Z‖*‖B⁻¹‖*‖Z‖*‖E‖ := by
  apply (norm_sub_le _ _).trans
  apply add_le_add le_rfl
  calc
    _ ≤ ‖E*Z*B⁻¹*Zᵀ‖*‖E‖ := l2_opNorm_mul _ _
    _ ≤ ‖E*Z*B⁻¹‖*‖Zᵀ‖*‖E‖ := by gcongr; exact l2_opNorm_mul _ _
    _ ≤ ‖E*Z‖*‖B⁻¹‖*‖Zᵀ‖*‖E‖ := by gcongr; exact l2_opNorm_mul _ _
    _ ≤ _ := by rw [norm_transpose_real]; gcongr; exact l2_opNorm_mul _ _

/-- The two unscaled signal columns embedded in their respective observation blocks. -/
noncomputable def sphericalSignalDesign (r : ℕ) (ρ : ℝ)
    (z : EuclideanSpace ℝ (Fin r ⊕ Fin r)) : Matrix (Fin r ⊕ Fin r) (Fin 2) ℝ :=
  Matrix.of fun k i ↦ (((sphericalSignalMap (Fin r) 0 i)ᵀ) *ᵥ
    (sphericalSignalMap (Fin r) ρ i *ᵥ z)) k

open Classical in
/-- Entrywise connection to the shifted sample pencil in signal and bulk coordinates.
The signal columns are divided by √n, as are the columns of the supplied bulk design Z.
The penalty shift J is added back on the diagonal. -/
theorem sphericalSignalSchur_eq {r n : ℕ} {b : Type*} [Fintype b]
    (ρ : ℝ) (z : EuclideanSpace ℝ (Fin r ⊕ Fin r))
    (E : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ) (Z : Matrix (Fin r ⊕ Fin r) b ℝ)
    (J : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix b b ℝ) (i j : Fin 2) :
    let P := sphericalSignalMap (Fin r) 0
    let L := sphericalSignalMap (Fin r) ρ
    let D := (Real.sqrt n)⁻¹ • sphericalSignalDesign r ρ z
    let A := E-E*Z*B⁻¹*Zᵀ*E
    signalSchurComplement (fromBlocks (J+Dᵀ*E*D) (Dᵀ*E*Z) (Zᵀ*E*D) B) i j =
      J i j + signalEntry n (L i) (L j) (P i*A*(P j)ᵀ) z := by
  intro P L D A
  let V := sphericalSignalDesign r ρ z
  rw [signalSchurComplement_of_design]
  change J i j + (Dᵀ*A*D) i j = _
  congr 1
  have hscale : Dᵀ*A*D = (n:ℝ)⁻¹ • (Vᵀ*A*V) := by
    simp only [D, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), V]
  rw [hscale]
  change (n:ℝ)⁻¹ * ((Vᵀ*A) i ⬝ᵥ (fun k ↦ V k j)) = _
  rw [mul_apply_eq_vecMul, ← dotProduct_mulVec]
  change (n:ℝ)⁻¹ * (((P i)ᵀ *ᵥ (L i *ᵥ z)) ⬝ᵥ (A *ᵥ ((P j)ᵀ *ᵥ (L j *ᵥ z)))) = _
  rw [dotProduct_comm, dotProduct_transpose_mulVec]
  simp only [signalEntry, ← Matrix.mulVec_mulVec]

open Classical in
/-- Frozen-bulk moments of the actual 2×2 Schur complement in the restored design.
The mean includes the deterministic penalty contribution. -/
theorem sphericalSignalSchur_moments {r n : ℕ} {b : Type*} [Fintype b] (hr : r ≤ n)
    (ρ : ℝ) (hρ : |ρ| ≤ 1)
    (E : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ) (Z : Matrix (Fin r ⊕ Fin r) b ℝ)
    (J : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix b b ℝ) (i j : Fin 2) :
    let P := sphericalSignalMap (Fin r) 0
    let A := E-E*Z*B⁻¹*Zᵀ*E
    let K := P i*A*(P j)ᵀ
    let X := fun z ↦
      let D := (Real.sqrt n)⁻¹ • sphericalSignalDesign r ρ z
      signalSchurComplement (fromBlocks (J+Dᵀ*E*D) (Dᵀ*E*Z) (Zᵀ*E*D) B) i j
    let μ := stdGaussian (EuclideanSpace ℝ (Fin r ⊕ Fin r))
    (∫ z, X z ∂μ) = J i j + (if i=j then 1 else ρ)*K.trace/n ∧
      Var[X; μ] ≤ 4*‖A‖^2/n := by
  intro P A K X μ
  let L := sphericalSignalMap (Fin r) ρ
  have he : X = fun z ↦ J i j + signalEntry n (L i) (L j) K z :=
    funext fun z ↦ sphericalSignalSchur_eq ρ z E Z J B i j
  obtain ⟨h₂,hm,hv⟩ := sphericalSignalEntry_moments hr ρ hρ i j K
  rw [he, integral_add (integrable_const _) (h₂.integrable (by norm_num)), integral_const,
    probReal_univ, one_smul, hm, variance_const_add h₂.aestronglyMeasurable]
  refine ⟨rfl, hv.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n))⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (spherical_effective_block_norm A i j) 2) (by norm_num)

open Filter Set
open scoped Topology

/-- At a fixed exterior parameter, convergence of a normalized block trace suffices
for convergence of the corresponding signal entry. The kernel need only be bounded
on bulk events of probability tending to one. -/
theorem sphericalSignalEntry_tendsTo_of_trace {Ω β : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (β n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (r : ℕ → ℕ) (hr : ∀ n, r n ≤ n) (ρ : ℝ) (hρ : |ρ| ≤ 1) (i j : Fin 2)
    (Y : ∀ n, Ω n → β n) (z : ∀ n, Ω n → EuclideanSpace ℝ (Fin (r n) ⊕ Fin (r n)))
    (hY : ∀ n, AEMeasurable (Y n) (P n)) (hz : ∀ n, HasLaw (z n) (stdGaussian _) (P n))
    (hi : ∀ n, IndepFun (Y n) (z n) (P n))
    (K : ∀ n, β n → Matrix (Fin (r n)) (Fin (r n)) ℝ) (hK : ∀ n, Measurable (K n))
    (G : ∀ n, Set (β n)) (hG : ∀ n, MeasurableSet (G n)) {C a : ℝ}
    (hC : ∀ n b, b ∈ G n → ‖K n b‖ ≤ C)
    (hgood : Tendsto (fun n ↦ P n {ω | Y n ω ∉ G n}) atTop (𝓝 0))
    (ht : TendsToZeroInProbability P fun n ω ↦
      (if i = j then 1 else ρ)*(K n (Y n ω)).trace/n - a) :
    TendsToZeroInProbability P fun n ω ↦
      signalEntry n (sphericalSignalMap _ ρ i) (sphericalSignalMap _ ρ j)
        (K n (Y n ω)) (z n ω) - a := by
  intro ε hε
  let δ := ε/2
  have hd : 0 < δ := half_pos hε
  let m n (ω : Ω n) := (if i=j then 1 else ρ)*(K n (Y n ω)).trace/n
  let X n (ω : Ω n) := signalEntry n (sphericalSignalMap _ ρ i) (sphericalSignalMap _ ρ j)
    (K n (Y n ω)) (z n ω)
  let bad n := {ω | Y n ω ∈ G n ∧ δ ≤ |X n ω - m n ω|}
  have hc := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (4*C^2/δ^2))
  rw [ENNReal.ofReal_zero] at hc
  have hb : Tendsto (fun n ↦ P n (bad n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ ↦ zero_le)
    intro n
    have h := sphericalSignalEntry_independent_tail (P n) (hr n) ρ hρ i j (Y n) (z n)
      (hY n) (hz n) (hi n) (K n) (hK n) (hG n) (hC n) hd
    refine h.trans ?_
    rw [div_right_comm (4*C^2) (n:ℝ) (δ^2)]
    exact mul_le_of_le_one_right' (prob_le_one)
  have hlim := (hgood.add hb).add (ht δ hd)
  simp only [zero_add] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
  intro n
  refine (measure_mono (t := ({ω | Y n ω ∉ G n} ∪ bad n) ∪ {ω | δ ≤ |m n ω-a|}) ?_).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  intro ω hω
  change ε ≤ |X n ω - a| at hω
  by_cases hg : Y n ω ∈ G n
  · by_cases hx : δ ≤ |X n ω - m n ω|
    · exact Or.inl (Or.inr ⟨hg,hx⟩)
    · apply Or.inr
      have htri := abs_add_le (X n ω-m n ω) (m n ω-a)
      rw [sub_add_sub_cancel] at htri
      dsimp [δ] at *
      linarith
  · exact Or.inl (Or.inl hg)

end Papers.arxiv_2612_50207
