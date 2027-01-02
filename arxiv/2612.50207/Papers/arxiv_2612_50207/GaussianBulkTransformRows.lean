/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianMovingBulkTransport
public import Papers.arxiv_2612_50207.GaussianEffectiveTraceLimit
import Mathlib.Tactic

/-! # Independent Gaussian rows for the two canonical noise designs -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped Topology Matrix.Norms.L2Operator

local notation "I[" p "," q "]" => Fin p ⊕ Fin q
/-- Canonical noise observations before choosing a centering convention. -/
abbrev CanonicalBulkSample (n p q : ℕ) := Fin n → EuclideanSpace ℝ (I[p,q])

/-- Product law of the independent standard Gaussian bulk rows. -/
noncomputable def canonicalBulkLaw (n p q : ℕ) : Measure (CanonicalBulkSample n p q) :=
  Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 (1 : Matrix (I[p,q]) (I[p,q]) ℝ)

instance (n p q : ℕ) : IsProbabilityMeasure (canonicalBulkLaw n p q) := by
  unfold canonicalBulkLaw
  infer_instance

/-- The bulk Gram matrix for the two observed views, with divisor n. -/
noncomputable def canonicalBulkGram (n p q : ℕ) (c : Bool) (d : CanonicalBulkSample n p q) :
    Matrix (I[p,q]) (I[p,q]) ℝ :=
  bulkGram n (fromCols
    (ccaAnalysisRows (fun i (z : CanonicalBulkSample n p q) ↦ toLp 2 (z i ∘ Sum.inl)) 0 c d)
    (ccaAnalysisRows (fun i (z : CanonicalBulkSample n p q) ↦ toLp 2 (z i ∘ Sum.inr)) 0 c d))

/-- Raw rows for known means and unscaled orthonormal contrasts for sample centering. -/
noncomputable def canonicalBulkRows (n p q : ℕ) (c : Bool) (d : CanonicalBulkSample n p q) :
    Matrix (Fin (bulkRowCount c n)) (I[p,q]) ℝ := by
  cases c with
  | false => exact fun i ↦ (d i).ofLp
  | true =>
    cases n with
    | zero => exact 0
    | succ m =>
      exact (Classical.choose (exists_centeringContrast m))ᵀ * Matrix.of (fun i j ↦ d i j)

theorem canonicalBulkGram_eq_rows (n p q : ℕ) (c : Bool) (d : CanonicalBulkSample n p q) :
    canonicalBulkGram n p q c d = bulkGram n (canonicalBulkRows n p q c d) := by
  let Z : Matrix (Fin n) (I[p,q]) ℝ := Matrix.of (fun i j ↦ d i j)
  cases c with
  | false =>
    simp only [canonicalBulkGram,ccaAnalysisRows,Bool.false_eq_true,ite_false,sub_zero]
    change bulkGram n (fromCols Z.toCols₁ Z.toCols₂) = bulkGram n Z
    rw [fromCols_toCols]
  | true =>
    change bulkGram n (fromCols (sampleCenter n * Z.toCols₁)
      (sampleCenter n * Z.toCols₂)) = _
    rw [← mul_fromCols,fromCols_toCols]
    cases n with
    | zero => simp [bulkGram]
    | succ m =>
      exact congrArg ((↑(m+1:ℕ):ℝ)⁻¹ • ·)
        ((Classical.choose_spec (exists_centeringContrast m)).scatter_eq Z)

/-- The contrast rows have the same product row law as a fresh Gaussian sample of the
corresponding size. The Gram identity retains the original divisor. -/
theorem canonicalBulkRows_hasLaw (n p q : ℕ) (c : Bool) (hn : 0 < n) :
    HasLaw (fun d i ↦ toLp 2 (canonicalBulkRows n p q c d i))
      (canonicalBulkLaw (bulkRowCount c n) p q) (canonicalBulkLaw n p q) := by
  cases c with
  | false => exact ⟨measurable_id.aemeasurable,Measure.map_id⟩
  | true =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact ((Classical.choose_spec (exists_centeringContrast m)).measurePreserving_gaussianRows
      (0 : EuclideanSpace ℝ (I[p,q])) 1 PosSemidef.one).hasLaw

theorem canonicalBulkRows_coordinates (n p q : ℕ) (c : Bool) (hn : 0 < n) :
    HasLaw (fun d (j : Fin (bulkRowCount c n) × (I[p,q])) ↦
      canonicalBulkRows n p q c d j.1 j.2) (Measure.pi fun _ ↦ gaussianReal 0 1)
      (canonicalBulkLaw n p q) := by
  let γ := gaussianReal 0 1
  let r := bulkRowCount c n
  have hcoords : MeasurePreserving (ofLp : EuclideanSpace ℝ (I[p,q]) → (I[p,q]) → ℝ)
      (stdGaussian _) (Measure.pi fun _ ↦ γ) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  have hflat : MeasurePreserving (MeasurableEquiv.curry (Fin r) (I[p,q]) ℝ).symm
      (Measure.pi fun _ : Fin r ↦ Measure.pi fun _ : (I[p,q]) ↦ γ)
      (Measure.pi fun _ : Fin r × (I[p,q]) ↦ γ) := by
    refine ⟨(MeasurableEquiv.curry _ _ _).symm.measurable, ?_⟩
    simpa only [Measure.infinitePi_eq_pi] using Measure.infinitePi_map_curry_symm
      (fun _ : Fin r ↦ fun _ : (I[p,q]) ↦ γ)
  have hj := canonicalBulkRows_hasLaw n p q c hn
  change HasLaw _ (Measure.pi fun _ : Fin r ↦ multivariateGaussian 0 1) (canonicalBulkLaw n p q) at hj
  rw [multivariateGaussian_zero_one] at hj
  exact hflat.fun_comp_hasLaw ((measurePreserving_pi _ _ (fun _ : Fin r ↦ hcoords)).fun_comp_hasLaw hj)

/-- The Gaussian design norm divided by √n is bounded on events of probability
tending to one, for raw rows and independent centering contrasts. -/
theorem canonicalBulkRows_design_bound (p q : ℕ → ℕ) {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n:ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n:ℝ)/n) atTop (𝓝 k)) (c : Bool) :
    ∃ M : ℝ, 0 ≤ M ∧ Tendsto (fun n ↦ canonicalBulkLaw n (p n) (q n)
      {d | (Real.sqrt n)⁻¹ * ‖canonicalBulkRows n (p n) (q n) c d‖ ≤ M}ᶜ) atTop (𝓝 0) := by
  let D := g+k+1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨gaussianDesignBound (2*D) 1, by dsimp [gaussianDesignBound]; positivity, ?_⟩
  have hrgrow : Tendsto (bulkRowCount c) atTop atTop := by
    cases c
    · exact tendsto_id
    · exact tendsto_sub_atTop_nat 1
  have hrate := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.comp hrgrow)
  apply (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (canonicalBulkLaw n (p n) (q n)) _)).mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate
    (.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [(hp.add hq).eventually_lt_const (lt_add_one (g+k)), eventually_ge_atTop (2 : ℕ)]
    with n hsum hn
  have hn₀ : 0 < n := by omega
  have hr : bulkRowCount c n ≤ n := by cases c <;> simp [bulkRowCount]
  have hr₂ : n ≤ 2 * bulkRowCount c n := by cases c <;> simp [bulkRowCount] <;> omega
  have hd : (Fintype.card (I[p n,q n]) : ℝ) ≤ (2*D)*bulkRowCount c n := by
    simp only [Fintype.card_sum,Fintype.card_fin,Nat.cast_add]
    calc
      _ ≤ D*n := (div_le_iff₀ (Nat.cast_pos.mpr hn₀ : 0 < (n:ℝ))).mp (by rw [add_div]; exact hsum.le)
      _ ≤ D*(2*(bulkRowCount c n:ℝ)) := mul_le_mul_of_nonneg_left (by exact_mod_cast hr₂) hD.le
      _ = _ := by ring
  let W := canonicalBulkRows n (p n) (q n) c
  let R := fun (i : Fin (bulkRowCount c n)) d ↦ toLp 2 (W d i)
  have hj := canonicalBulkRows_hasLaw n (p n) (q n) c hn₀
  have hrow i : HasLaw (R i) (multivariateGaussian 0 1) (canonicalBulkLaw n (p n) (q n)) :=
    (measurePreserving_eval (fun _ : Fin (bulkRowCount c n) ↦ multivariateGaussian 0 1) i).fun_comp_hasLaw hj
  have hI : ‖(1 : Matrix (I[p n,q n]) (I[p n,q n]) ℝ)‖ ≤ 1 := by
    rw [← diagonal_one,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
    simp
  have ht := gaussian_design_opNorm_tail (S := (1 : Matrix (I[p n,q n]) (I[p n,q n]) ℝ))
    PosSemidef.one R ((iIndepFun_iff_hasLaw_pi_pi hrow).mpr hj) hrow (by positivity : 0 ≤ 2*D) hd hI
  apply (measureReal_mono ?_ (measure_ne_top (canonicalBulkLaw n (p n) (q n)) _)).trans ht
  intro d h
  change ¬ (Real.sqrt n)⁻¹ * ‖W d‖ ≤ gaussianDesignBound (2*D) 1 at h
  have hh := lt_of_not_ge h
  rw [← div_eq_inv_mul,lt_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn₀))] at hh
  change gaussianDesignBound (2*D) 1 * Real.sqrt (bulkRowCount c n) < ‖W d‖
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hr))
    (by dsimp [gaussianDesignBound]; positivity)) hh

end Papers.arxiv_2612_50207.SphericalDesign
