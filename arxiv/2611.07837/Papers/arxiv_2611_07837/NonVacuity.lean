/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo A. Gomes,
   "Quantifying and minimizing collision intensity in stationary crowd flow", arXiv:2611.07837
   (v2), https://arxiv.org/abs/2611.07837. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2611_07837.ExampleRadial

/-!
# Non-Vacuity Witnesses (Sections 3–6)

Unconditional, non-degenerate joint-hypothesis witnesses instantiating the headline theorems of
`arXiv:2611.07837` across Sections 3–6 on `unitSquare`, `openDisk 1`, and
`annularSector 1 2 α` (both convex `α = π / 2, κ = 1` and non-convex `α = 3 * π / 2, κ = -1`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix NNReal Real Topology

namespace Papers.arxiv_2611_07837

private lemma unitSquare_not_ball :
    ¬ ∃ (x₀ : R2) (R : ℝ), 0 < R ∧ (unitSquare : Set R2) = Metric.ball x₀ R := by
  rintro ⟨x₀, R, hR, heq⟩
  have hcl : closure (unitSquare : Set R2) = Metric.closedBall x₀ R := by
    rw [heq, closure_ball x₀ hR.ne']
  have hmem_cl : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      mkR2 a b ∈ Metric.closedBall x₀ R := fun a b ha hb ↦ by
    rw [← hcl]
    have hmem : ∀ ε : ℝ, 0 < ε → ∃ z ∈ (unitSquare : Set R2), dist z (mkR2 a b) < ε :=
      fun ε hε ↦ by
        let t := min (ε / 4) (1 / 4)
        have ht : 0 < t := lt_min (by linarith) (by norm_num)
        have htl : t ≤ 1 / 4 := min_le_right _ _
        let a' := if a ≤ 1 / 2 then a + t else a - t
        let b' := if b ≤ 1 / 2 then b + t else b - t
        refine ⟨mkR2 a' b', ?_, ?_⟩
        · rw [mem_unitSquare_iff]
          constructor
          · simp only [mkR2_apply_zero, a']
            split_ifs with h <;> constructor <;> linarith [ha.1, ha.2]
          · simp only [mkR2_apply_one, b']
            split_ifs with h <;> constructor <;> linarith [hb.1, hb.2]
        · rw [dist_eq_norm]
          have hsq : ‖mkR2 a' b' - mkR2 a b‖ ^ 2 = (a' - a) ^ 2 + (b' - b) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp [mkR2_apply_zero, mkR2_apply_one, Real.norm_eq_abs, sq_abs]
          have ha' : |a' - a| = t := by
            simp only [a']; split_ifs <;> simp [abs_of_pos ht]
          have hb' : |b' - b| = t := by
            simp only [b']; split_ifs <;> simp [abs_of_pos ht]
          have hsq_le : ‖mkR2 a' b' - mkR2 a b‖ ^ 2 < ε ^ 2 := by
            rw [hsq, ← sq_abs (a' - a), ← sq_abs (b' - b), ha', hb']
            have : t ≤ ε / 4 := min_le_left _ _
            nlinarith
          nlinarith [norm_nonneg (mkR2 a' b' - mkR2 a b)]
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨z, hz, hd⟩ := hmem ε hε
    exact ⟨z, hz, by rwa [dist_comm]⟩
  have hmem_fr : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      (a = 0 ∨ a = 1 ∨ b = 0 ∨ b = 1) → dist (mkR2 a b) x₀ = R := fun a b ha hb hedge ↦ by
    have hle : dist (mkR2 a b) x₀ ≤ R := Metric.mem_closedBall.mp (hmem_cl a b ha hb)
    have hnot : mkR2 a b ∉ Metric.ball x₀ R := by
      rw [← heq, mem_unitSquare_iff]
      simp only [mkR2_apply_zero, mkR2_apply_one, mem_Ioo, not_and_or, not_lt]
      rcases hedge with rfl | rfl | rfl | rfl <;> simp
    have hge : R ≤ dist (mkR2 a b) x₀ := by simpa [Metric.mem_ball] using hnot
    exact le_antisymm hle hge
  have hsq_d : ∀ a b : ℝ,
      dist (mkR2 a b) x₀ ^ 2 = (a - x₀ 0) ^ 2 + (b - x₀ 1) ^ 2 := fun a b ↦ by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [mkR2_apply_zero, mkR2_apply_one, Real.norm_eq_abs, sq_abs]
  have h01 := hmem_fr (1 / 2) 0 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (Or.inr (Or.inr (Or.inl rfl)))
  have h02 := hmem_fr (1 / 2) 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (Or.inr (Or.inr (Or.inr rfl)))
  have h10 := hmem_fr 0 (1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (Or.inl rfl)
  have h11 := hmem_fr 1 (1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (Or.inr (Or.inl rfl))
  have hc00 := Metric.mem_closedBall.mp
    (hmem_cl 0 0 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩)
  have hx1 : x₀ 1 = 1 / 2 := by
    have := congrArg (· ^ 2) (h01.trans h02.symm)
    rw [hsq_d, hsq_d] at this; linarith
  have hx0 : x₀ 0 = 1 / 2 := by
    have := congrArg (· ^ 2) (h10.trans h11.symm)
    rw [hsq_d, hsq_d] at this; linarith
  have hR_sq : R ^ 2 = 1 / 4 := by
    have := congrArg (· ^ 2) h01
    rw [hsq_d, hx0, hx1] at this; norm_num at this; linarith
  have hc_sq : (1 / 2 : ℝ) ≤ R ^ 2 := by
    have h1 : dist (mkR2 0 0) x₀ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hc00 2
    rw [hsq_d, hx0, hx1] at h1; linarith
  linarith

/-! ### Section 3 Witnesses -/

/-- Non-vacuity witness for `lemma_3_1_influx_asymptotics` and `lemma_3_1_influx_limit`
using the non-zero divergence-free linear saddle flow `v(x₀, x₁) = (x₀, -x₁)` and `m ≡ 1`. -/
theorem witness_section_3_lemma_3_1 :
    let v : R2 → R2 := fun x ↦ mkR2 (x 0) (-x 1)
    let m : R2 → ℝ := fun _ ↦ 1
    let x₀ : R2 := mkR2 (1 / 2) (1 / 2)
    (∃ ρ > 0, ∃ C : ℝ, 0 ≤ C ∧
      (∀ x ∈ ({x₀} : Set R2), Metric.closedBall x ρ ⊆ unitSquare) ∧
      ∀ x ∈ ({x₀} : Set R2), ∀ r, 0 < r → r < ρ →
        |influxRadius m v x r -
            r ^ 2 * m x * ∫ θ in (0 : ℝ)..(2 * π),
              negPart ⟪fderiv ℝ v x (eTheta θ), eTheta θ⟫_ℝ| ≤ C * r ^ (2 + (1 : ℝ))) ∧
    Tendsto (fun r : ℝ ↦ influxRadius m v x₀ r / (π * r ^ 2)) (𝓝[>] 0)
      (𝓝 (m x₀ / π * collisionIntegral (symmVelGrad v x₀))) := by
  intro v m x₀
  let L : R2 →L[ℝ] R2 :=
    ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
      (EuclideanSpace.single 0 1) -
    ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
      (EuclideanSpace.single 1 1)
  have hvL : v = L := funext fun x ↦ by
    ext i; fin_cases i <;> simp [v, L, mkR2_apply_zero, mkR2_apply_one]
  have hreg : LocalRegularity unitSquare v m 1 :=
    { alpha_pos := zero_lt_one
      alpha_le_one := le_rfl
      v_diff := by rw [hvL]; exact L.differentiable.differentiableOn
      v_fderiv_holder := fun K _ _ ↦ ⟨0, by
        rw [hvL]
        have hf : fderiv ℝ (L : R2 → R2) = fun _ ↦ L := funext fun x ↦ L.hasFDerivAt.fderiv
        rw [hf]
        exact fun _ _ _ _ ↦ by simp⟩
      m_nonneg := fun _ _ ↦ zero_le_one
      m_lip := fun _ _ _ ↦ ⟨0, fun _ _ _ _ ↦ by simp [m]⟩ }
  have hx₀ : x₀ ∈ (unitSquare : Set R2) := by
    rw [mem_unitSquare_iff]; simp [x₀, mkR2_apply_zero, mkR2_apply_one]; norm_num
  exact ⟨lemma_3_1_influx_asymptotics hreg isCompact_singleton (singleton_subset_iff.mpr hx₀),
    lemma_3_1_influx_limit hreg hx₀⟩

/-- Non-vacuity witness for `proposition_3_2_collision_integral` on the non-zero traceless
symmetric saddle matrix `diag(1, -1)` giving `I(A) = 2`. -/
theorem witness_section_3_proposition_3_2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    collisionIntegral A = 2 := by
  intro A
  have hA : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hspec : A.trace = (1 : ℝ) + (-1) ∧ A.det = (1 : ℝ) * (-1) := by
    constructor <;> simp [A, Matrix.trace_fin_two, Matrix.det_fin_two]
  have h := proposition_3_2_collision_integral A hA 1 (-1) (by norm_num) hspec
  norm_num at h; exact h

/-! ### Section 4 Witnesses -/

/-- Non-vacuity witness for `section_4_2_c2_influx_limit` with `ψ(x) = (x₀² - x₁²) / 2`. -/
theorem witness_section_4_2_c2 :
    let ψ : R2 → ℝ := fun x ↦ (x 0 ^ 2 - x 1 ^ 2) / 2
    let x₀ : R2 := mkR2 (1 / 2) (1 / 2)
    Tendsto (fun r : ℝ ↦ influxRadius (fun _ ↦ 1) (perpGradFn ψ) x₀ r / (π * r ^ 2))
      (𝓝[>] 0) (𝓝 ((1 / π) * ‖td2Classical ψ x₀‖)) := by
  intro ψ x₀
  have hcd : ContDiff ℝ 2 ψ :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)).div_const 2
  have hx₀ : x₀ ∈ (unitSquare : Set R2) := by
    rw [mem_unitSquare_iff]; simp [x₀, mkR2_apply_zero, mkR2_apply_one]; norm_num
  exact section_4_2_c2_influx_limit hx₀ hcd.contDiffAt

/-- Non-vacuity witness for `lemma_4_1_distributional_kernel` and
`proposition_4_2_kernel_geometry` (both non-disk `unitSquare` and disk `openDisk 1`). -/
theorem witness_section_4_kernel :
    (zeroTraceKernel unitSquare = ⊥) ∧
    (∃ q₀ : W1p volume (openDisk 1) 1,
      W1p.value q₀ =ᵐ[volume.restrict (openDisk 1 : Set R2)] diskKernelGen 0 1 ∧
      zeroTraceKernel (openDisk 1) = Submodule.span ℝ {q₀}) ∧
    (∃ α β γ δ : ℝ,
      W1p.value (smoothToW1p admissibleDomain_unitSquare.isBounded isOpen_univ (subset_univ _)
        (quadKernelPoly 1 0 0 0) (contDiff_quadKernelPoly 1 0 0 0).contDiffOn)
        =ᵐ[volume.restrict (unitSquare : Set R2)] quadKernelPoly α β γ δ) := by
  have hΩsq := admissibleDomain_unitSquare
  have hΩd := admissibleDomain_openDisk (zero_lt_one : (0 : ℝ) < 1)
  have hsq := (proposition_4_2_kernel_geometry hΩsq.nonempty hΩsq.isLipschitz hΩsq.isConnected).1
    unitSquare_not_ball
  have hdk := (proposition_4_2_kernel_geometry hΩd.nonempty hΩd.isLipschitz hΩd.isConnected).2
    0 1 zero_lt_one (by ext x; rw [mem_openDisk_iff, Metric.mem_ball, dist_zero_right])
  let q := smoothToW1p hΩsq.isBounded isOpen_univ (subset_univ _)
    (quadKernelPoly 1 0 0 0) (contDiff_quadKernelPoly 1 0 0 0).contDiffOn
  have hq0 : HasDistTD2L1 unitSquare q 0 :=
    (corollary_6_2_zero_collision_minimizers hΩsq.nonempty hΩsq.isLipschitz hΩsq.isConnected
      1 0 0 0).1
  have hloc : LocallyIntegrableOn (W1p.value q) (unitSquare : Set R2) volume :=
    IntegrableOn.locallyIntegrableOn (memLp_one_iff_integrable.mp (Lp.memLp (W1p.value q)))
  have hint0_lp : ∀ (φ : 𝓓(unitSquare, ℝ)) (i : Fin 2),
      ∫ x in (unitSquare : Set R2),
        φ x * (0 : Lp R2 1 (volume.restrict (unitSquare : Set R2))) x i = 0 :=
    fun φ i ↦ (integral_congr_ae
      ((Lp.coeFn_zero R2 1 (volume.restrict (unitSquare : Set R2))).mono
        fun x hx ↦ by dsimp only; rw [hx, Pi.zero_apply, PiLp.zero_apply, mul_zero])).trans
      (integral_zero _ _)
  have hker := lemma_4_1_distributional_kernel hΩsq.isConnected hloc
    (fun φ ↦ (hq0.1 φ).trans (hint0_lp φ 0))
    (fun φ ↦ (hq0.2 φ).trans (hint0_lp φ 1))
  exact ⟨hsq, hdk, hker⟩

/-! ### Sections 4.4 & 5 Witnesses -/

/-- Non-vacuity witness for `proposition_4_4_coercivity`, `lemma_5_1_relaxed_dense_closedness`,
`proposition_5_2_compactness`, `corollary_5_3_sublevels`, `theorem_5_4_existence`,
`theorem_5_5_strict_recovery`, `theorem_5_6_relaxation_identity`, and `proposition_5_7_duality`
on `unitSquare` with non-zero boundary lifting `squareMinFamily 0`. -/
theorem witness_section_5_variational :
    let hΩ := admissibleDomain_unitSquare
    let ψb := smoothToW1p hΩ.isBounded isOpen_univ (subset_univ _) (squareMinFamily 0)
      (contDiff_squareMinFamily 0).contDiffOn
    (∃ C : ℝ, 0 < C ∧ ∀ ψ ∈ AdmissibleB unitSquare ψb,
      ‖ψ - kernelProj unitSquare ψ‖ ≤
        C * (1 + ((td2Measure unitSquare ψ).variation Set.univ).toReal)) ∧
    (∃ ψ_star ∈ AdmissibleB unitSquare ψb,
      ∀ ψ ∈ AdmissibleB unitSquare ψb,
        relaxedEnergy unitSquare ψ_star ≤ relaxedEnergy unitSquare ψ) ∧
    (∃ Z_star ∈ DualAdmissible unitSquare,
      ∀ ψ_star ∈ AdmissibleB unitSquare ψb,
        (∀ ψ ∈ AdmissibleB unitSquare ψb,
          relaxedEnergy unitSquare ψ_star ≤ relaxedEnergy unitSquare ψ) →
        relaxedEnergy unitSquare ψ_star = 2 / π) ∧
    (∀ ψ ∈ AdmissibleB unitSquare ψb,
      relaxedEnv unitSquare ψb ψ = relaxedEnergyExt unitSquare ψb ψ) := by
  intro hΩ ψb
  have h63 := proposition_6_3_nonuniqueness
  have h0 := h63.1 0 ⟨le_rfl, by positivity⟩
  have hψbA : ψb ∈ AdmissibleA unitSquare ψb := h0.1
  have hgb : HasDistTD2L1 unitSquare ψb
      ((memLp_td2Classical_of_contDiffOn hΩ.isBounded isOpen_univ (subset_univ _)
        (contDiff_squareMinFamily 0).contDiffOn).toLp (td2Classical (squareMinFamily 0))) := h0.2.1
  have hlift : FiniteEnergyLifting unitSquare ψb := finiteEnergyLifting_iff.mpr ⟨_, hgb⟩
  have hcoerc := (proposition_4_4_coercivity hΩ.nonempty hΩ.isLipschitz hΩ.isConnected).2 ψb hlift
  have htex := theorem_5_4_existence hΩ.nonempty hΩ.isLipschitz hΩ.isConnected hlift
  have hrel := theorem_5_6_relaxation_identity hΩ hlift
  have hdual := proposition_5_7_duality hΩ hlift hgb
  obtain ⟨Z_star, hZA, _, _, _⟩ := hdual.1
  refine ⟨hcoerc, htex, ⟨Z_star, hZA, fun ψ_star hB hmin ↦ ?_⟩, fun ψ _ ↦ hrel.1 ψ⟩
  exact le_antisymm ((hmin ψb (admissibleA_subset_admissibleB hψbA)).trans_eq h0.2.2.2.1)
    (h0.2.2.2.2.1 ψ_star hB)

/-- Non-vacuity witness for `proposition_5_8_smooth_optimality` and `proposition_6_1_radial_sector`
on both a convex quarter-annulus (`α = π / 2, κ = 1`) and a non-convex three-quarter annulus
(`α = 3 * π / 2, κ = -1`). -/
theorem witness_section_6_radial :
    let hα1 : 0 < π / 2 := by positivity
    let hα1' : π / 2 < 2 * π := by linarith [Real.pi_pos]
    let hα2 : 0 < 3 * π / 2 := by positivity
    let hα2' : 3 * π / 2 < 2 * π := by linarith [Real.pi_pos]
    let hΩ1 := admissibleDomain_annularSector zero_lt_one one_lt_two hα1 hα1'
    let hΩ2 := admissibleDomain_annularSector zero_lt_one one_lt_two hα2 hα2'
    let ψ1 := smoothToW1p hΩ1.isBounded (isOpen_sectorSlit (π / 2))
      (fun _ h ↦ (closure_annularSector_subset zero_lt_one hα1' h).1)
      (radialStream 1 (π / 2)) (contDiffOn_radialStream 1 (π / 2))
    let ψ2 := smoothToW1p hΩ2.isBounded (isOpen_sectorSlit (3 * π / 2))
      (fun _ h ↦ (closure_annularSector_subset zero_lt_one hα2' h).1)
      (radialStream (-1) (3 * π / 2)) (contDiffOn_radialStream (-1) (3 * π / 2))
    relaxedEnergy (annularSector 1 2 (π / 2)) ψ1 = Real.log 2 ∧
    relaxedEnergy (annularSector 1 2 (3 * π / 2)) ψ2 = 3 * Real.log 2 := by
  intro hα1 hα1' hα2 hα2' hΩ1 hΩ2 ψ1 ψ2
  have h1 := proposition_6_1_radial_sector (ρ := 1) (R := 2) (α := π / 2)
    zero_lt_one one_lt_two hα1 hα1' 1
  have h2 := proposition_6_1_radial_sector (ρ := 1) (R := 2) (α := 3 * π / 2)
    zero_lt_one one_lt_two hα2 hα2' (-1)
  have hπ : π ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_⟩
  · simpa [show (2 : ℝ) / 1 = 2 by norm_num] using h1.2.2.2.1.trans (by field_simp; ring)
  · simpa [show (2 : ℝ) / 1 = 2 by norm_num] using h2.2.2.2.1.trans (by field_simp; ring)

/-- Non-vacuity witness for `corollary_6_2_zero_collision_minimizers`,
`proposition_6_3_nonuniqueness`, and `section_6_4_disk_saddle_competitor`. -/
theorem witness_section_6_square_and_disk :
    let hΩsq := admissibleDomain_unitSquare
    let hΩd := admissibleDomain_openDisk (zero_lt_one : (0 : ℝ) < 1)
    let q := smoothToW1p hΩsq.isBounded isOpen_univ (subset_univ _)
      (quadKernelPoly 1 0 0 0) (contDiff_quadKernelPoly 1 0 0 0).contDiffOn
    (∀ ψ ∈ AdmissibleB unitSquare q, relaxedEnergy unitSquare ψ = 0 ↔ ψ = q) ∧
    (∃ a₁ ∈ Icc (0 : ℝ) (π ^ 2)⁻¹, ∃ a₂ ∈ Icc (0 : ℝ) (π ^ 2)⁻¹, a₁ ≠ a₂) ∧
    (∃ ψ_star ∈ AdmissibleB (openDisk 1)
        (smoothToW1p hΩd.isBounded isOpen_univ (subset_univ _) (diskSaddleCompetitor 1 1 0)
          (contDiff_diskSaddleCompetitor 1 1 0).contDiffOn),
      relaxedEnergy (openDisk 1) ψ_star ≤ 53 / 36) := by
  intro hΩsq hΩd q
  have h62 := (corollary_6_2_zero_collision_minimizers hΩsq.nonempty hΩsq.isLipschitz
    hΩsq.isConnected 1 0 0 0).2.2.2.2.1 unitSquare_not_ball
  have hpos : (0 : ℝ) < (π ^ 2)⁻¹ := by positivity
  have h64 := section_6_4_disk_saddle_competitor (R := 1) (κ := 1) zero_lt_one zero_lt_one
  obtain ⟨ψs, hψsB, _, hle, _⟩ := h64.2.2.2.2.2.2
  exact ⟨h62, ⟨0, ⟨le_rfl, hpos.le⟩, (π ^ 2)⁻¹, ⟨hpos.le, le_rfl⟩, hpos.ne⟩,
    ⟨ψs, hψsB, by simpa using hle⟩⟩

end Papers.arxiv_2611_07837
