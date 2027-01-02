/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianNoiseExceedance
public import Papers.arxiv_2612_50207.GaussianNoiseEdgeRestoration
import Mathlib.Tactic

/-! # From strong convergence to the Gaussian noise upper edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology ENNReal NNReal

private abbrev GaussianArraySpace (n p q : ℕ) := (Fin n × (Fin p ⊕ Fin q)) → ℝ

/-- The sum of the two marginal spectral measures tested against a continuous
function. Both views use the original divisor. -/
noncomputable def bulkRootTestIntegral {p q m : ℕ} (n : ℕ)
    (W : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) (x y : ℝ) (f : C(ℝ,ℝ)) : ℝ :=
  let v := fun j ↦ selectedRidgeDirection x y j (bulkGram n W)
  ∑ j, (blockSpectralWeight n Sum.inl (v j) + blockSpectralWeight n Sum.inr (v j)) *
    f (selectedRidgeRoot x y j (bulkGram n W))

/-- The spectral norm of a continuous test of the whitened noise pencil,
written as the largest absolute value on its roots and zero for an empty pencil. -/
noncomputable def bulkRootTestNorm {p q m : ℕ} (n : ℕ)
    (W : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) (x y : ℝ) (f : C(ℝ,ℝ)) : ℝ :=
  ((Finset.univ.sup fun j ↦ ‖f (selectedRidgeRoot x y j (bulkGram n W))‖₊ : ℝ≥0) : ℝ)

/-- A trace and norm version of strong convergence, in probability, for a
single standard Gaussian noise experiment. The same finite measure governs the
weighted traces and the essential suprema for all nonnegative continuous tests.
This hypothesis does not specify a support endpoint. -/
def StandardGaussianRidgeContinuousCalculus (g k x y : ℝ) : Prop :=
  ∀ p q : ℕ → ℕ, Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g) →
    Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k) →
    ∃ ν : FiniteMeasure (Icc (-1 : ℝ) 1), ∀ f : C(ℝ,ℝ), (∀ a, 0 ≤ f a) →
      let P (n : ℕ) : Measure ((Fin n × (Fin (p n) ⊕ Fin (q n))) → ℝ) :=
        Measure.pi fun _ ↦ gaussianReal 0 1
      let W (n : ℕ) (z : (Fin n × (Fin (p n) ⊕ Fin (q n))) → ℝ) i j := z (i,j)
      let μ := (ν : Measure (Icc (-1 : ℝ) 1))
      TendsToZeroInProbability P (fun n z ↦ bulkRootTestIntegral n (W n z) x y f -
        ∫ a, f (a:ℝ) ∂μ) ∧
      TendsToZeroInProbability P (fun n z ↦ bulkRootTestNorm n (W n z) x y f -
        (eLpNorm (fun a : Icc (-1 : ℝ) 1 ↦ f (a:ℝ)) ∞ μ).toReal)

private theorem limit_zero_of_two_comparisons {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Y : ∀ n, Ω n → ℝ) {b : ℝ} (h₀ : TendsToZeroInProbability P Y)
    (hb : TendsToZeroInProbability P (fun n z ↦ Y n z-b)) : b = 0 := by
  by_contra h
  let δ := |b|/3
  have hp : 0 < δ := div_pos (abs_pos.mpr h) (by norm_num)
  have ht := (h₀ δ hp).add (hb δ hp)
  rw [zero_add] at ht
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const (zero_lt_one : (0:ℝ≥0∞) < 1)).exists
  let A := {z : Ω n | δ ≤ |Y n z|}
  let B := {z : Ω n | δ ≤ |Y n z-b|}
  have hc : (univ : Set (Ω n)) ⊆ A ∪ B := by
    intro z _
    by_contra hbad
    have ha := abs_lt.mp (show |Y n z| < δ from lt_of_not_ge (fun hh ↦ hbad (Or.inl hh)))
    have hb' := abs_lt.mp (show |Y n z-b| < δ from lt_of_not_ge (fun hh ↦ hbad (Or.inr hh)))
    have hlt : |b| < 3*δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    dsimp only [δ] at hlt
    linarith
  have hall := (measure_mono (μ := P n) hc).trans (measure_union_le A B)
  rw [measure_univ] at hall
  exact hn.not_ge hall

/-- Trace and norm convergence for continuous tests implies the sharp Gaussian
upper bound. The positive-part test vanishes in the limiting trace measure,
so its limiting essential supremum is zero as well. -/
theorem StandardGaussianRidgeContinuousCalculus.upperEdge {g k x y : ℝ}
    (h : StandardGaussianRidgeContinuousCalculus g k x y)
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    StandardGaussianRidgeNoiseUpperEdge g k x y := by
  intro p q hp hq η hη
  let e := (candidateEdgeValues g k (x,y)).1
  let f : C(ℝ,ℝ) := ⟨fun a ↦ max (a-e) 0, (continuous_id.sub continuous_const).max continuous_const⟩
  let P (n : ℕ) : Measure (GaussianArraySpace n (p n) (q n)) := Measure.pi fun _ ↦ gaussianReal 0 1
  let W (n : ℕ) (z : GaussianArraySpace n (p n) (q n)) (i : Fin n) (j : Fin (p n) ⊕ Fin (q n)) := z (i,j)
  obtain ⟨ν,hν⟩ := h p q hp hq
  let μ := (ν : Measure (Icc (-1 : ℝ) 1))
  obtain ⟨htr,hop⟩ := hν f (fun _ ↦ le_max_right _ _)
  have hmass := bulkRootExcess_tendsto_of_traces P W hg hk hx hy hp hq
    (fun s hs ↦ gaussian_bulkResolventTraces_tendsto_exterior P W
      (.of_forall fun _ ↦ HasLaw.id) hg hk hx hy hs hp hq (bulkRowCount_div_tendsto_one false))
  have hmatch (n : ℕ) (z : GaussianArraySpace n (p n) (q n)) :
      bulkRootTestIntegral n (W n z) x y f = bulkRootExcess n (W n z) x y e := rfl
  have hzero : (∫ a, f (a:ℝ) ∂μ) = 0 := limit_zero_of_two_comparisons P
    (fun n z ↦ bulkRootTestIntegral n (W n z) x y f) (by simpa only [hmatch] using hmass) htr
  have hf : Continuous (fun a : Icc (-1:ℝ) 1 ↦ f (a:ℝ)) := f.continuous.comp continuous_subtypeVal
  have hae : (fun a : Icc (-1:ℝ) 1 ↦ f (a:ℝ)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ le_max_right _ _)
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hzero
  have hlinf : eLpNorm (fun a : Icc (-1:ℝ) 1 ↦ f (a:ℝ)) ∞ μ = 0 := by
    rw [eLpNorm_congr_ae hae, eLpNorm_zero]
  change TendsToZeroInProbability P (fun n z ↦ bulkRootTestNorm n (W n z) x y f -
    (eLpNorm (fun a : Icc (-1:ℝ) 1 ↦ f (a:ℝ)) ∞ μ).toReal) at hop
  simp only [hlinf, ENNReal.toReal_zero, sub_zero] at hop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hop η hη) (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  rintro z ⟨j,hj⟩
  let d := selectedRidgeRoot x y j (bulkGram n (W n z))
  have hd : e+η < d := hj
  have ha : η ≤ f d := (by linarith : η ≤ d-e).trans (le_max_left _ _)
  have hsup : ‖f d‖₊ ≤ (Finset.univ.sup fun a ↦
      ‖f (selectedRidgeRoot x y a (bulkGram n (W n z)))‖₊) :=
    Finset.le_sup (f := fun a ↦ ‖f (selectedRidgeRoot x y a (bulkGram n (W n z)))‖₊)
      (Finset.mem_univ j)
  have hmax : ‖f d‖ ≤ bulkRootTestNorm n (W n z) x y f := NNReal.coe_le_coe.mpr hsup
  exact (ha.trans ((le_abs_self (f d)).trans hmax)).trans (le_abs_self _)

open scoped Matrix.Norms.L2Operator

/-- The ordinary empirical spectral trace with divisor n. This normalization
multiplies the empirical probability measure by the dimension-to-sample ratio. -/
noncomputable def bulkRootOrdinaryIntegral {p q m : ℕ} (n : ℕ)
    (W : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) (x y : ℝ) (f : C(ℝ,ℝ)) : ℝ :=
  (∑ j, f (selectedRidgeRoot x y j (bulkGram n W))) / n

/-- Weak convergence of the ordinary spectral measure and norm convergence for
the single polynomial 1+a to the essential supremum under the same measure. -/
def StandardGaussianRidgeWeakTraceAndAffineNorm (g k x y : ℝ) : Prop :=
  ∀ p q : ℕ → ℕ, Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g) →
    Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k) →
    ∃ ν : FiniteMeasure (Icc (-1 : ℝ) 1),
      let P (n : ℕ) : Measure ((Fin n × (Fin (p n) ⊕ Fin (q n))) → ℝ) :=
        Measure.pi fun _ ↦ gaussianReal 0 1
      let W (n : ℕ) (z : (Fin n × (Fin (p n) ⊕ Fin (q n))) → ℝ) i j := z (i,j)
      let μ := (ν : Measure (Icc (-1 : ℝ) 1))
      (∀ f : C(ℝ,ℝ), TendsToZeroInProbability P (fun n z ↦
        bulkRootOrdinaryIntegral n (W n z) x y f - ∫ a, f (a:ℝ) ∂μ)) ∧
      TendsToZeroInProbability P (fun n z ↦ bulkRootTestNorm n (W n z) x y
        ⟨fun a ↦ 1+a, continuous_const.add continuous_id⟩ -
        (eLpNorm (fun a : Icc (-1 : ℝ) 1 ↦ 1+(a:ℝ)) ∞ μ).toReal)

private theorem gaussian_array_design_bound {g k : ℝ} (p q : ℕ → ℕ) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) :
    let P (n : ℕ) : Measure (GaussianArraySpace n (p n) (q n)) := Measure.pi fun _ ↦ gaussianReal 0 1
    let W (n : ℕ) (z : GaussianArraySpace n (p n) (q n)) : Matrix (Fin n) (Fin (p n) ⊕ Fin (q n)) ℝ :=
      fun i j ↦ z (i,j)
    Tendsto (fun n ↦ P n {z | gaussianDesignBound (g+k+1) 1 < (Real.sqrt n)⁻¹ * ‖W n z‖})
      atTop (𝓝 0) := by
  intro P W
  let D := g+k+1
  have hD : 0 ≤ D := by dsimp [D]; linarith
  have hrate := Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  apply (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) _)).mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate
    (.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [(hp.add hq).eventually_lt_const (lt_add_one (g+k)), eventually_gt_atTop (0:ℕ)]
    with n hdim hn
  let K := Fin (p n) ⊕ Fin (q n)
  let γ := gaussianReal 0 1
  have hcur : MeasurePreserving (MeasurableEquiv.curry (Fin n) K ℝ) (P n)
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : K ↦ γ) := by
    refine ⟨(MeasurableEquiv.curry _ _ _).measurable, ?_⟩
    simpa only [Measure.infinitePi_eq_pi] using
      Measure.infinitePi_map_curry (fun _ : Fin n ↦ fun _ : K ↦ γ)
  have hvec : MeasurePreserving (WithLp.toLp 2 : (K → ℝ) → _) (Measure.pi fun _ : K ↦ γ)
      (stdGaussian (EuclideanSpace ℝ K)) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  let R := fun (i : Fin n) (z : GaussianArraySpace n (p n) (q n)) ↦ WithLp.toLp 2 (W n z i)
  have hj : HasLaw (fun z i ↦ R i z) (Measure.pi fun _ : Fin n ↦ stdGaussian _) (P n) :=
    (measurePreserving_pi _ _ (fun _ : Fin n ↦ hvec)).fun_comp_hasLaw hcur.hasLaw
  have hrow (i : Fin n) : HasLaw (R i) (stdGaussian _) (P n) :=
    (measurePreserving_eval (fun _ : Fin n ↦ stdGaussian _) i).fun_comp_hasLaw hj
  have hd : (Fintype.card K : ℝ) ≤ D*n := by
    simp only [K, Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn : 0 < (n:ℝ))).mp (by rw [add_div]; exact hdim.le)
  have hI : ‖(1 : Matrix K K ℝ)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    simp
  have ht := gaussian_design_opNorm_tail (S := (1 : Matrix K K ℝ)) PosSemidef.one R
    ((iIndepFun_iff_hasLaw_pi_pi hrow).2 hj)
    (fun i ↦ by simpa only [multivariateGaussian_zero_one] using hrow i) hD hd hI
  apply (measureReal_mono ?_ (measure_ne_top (P n) _)).trans ht
  intro z hz
  change gaussianDesignBound D 1 < (Real.sqrt n)⁻¹ * ‖W n z‖ at hz
  change gaussianDesignBound D 1 * Real.sqrt n < ‖W n z‖
  rwa [← div_eq_inv_mul, lt_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))] at hz

private theorem ordinary_cutoff_tendsto {g k x y : ℝ} (p q : ℕ → ℕ)
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) :
    let e := (candidateEdgeValues g k (x,y)).1
    let f : C(ℝ,ℝ) := ⟨fun a ↦ max (a-e) 0, (continuous_id.sub continuous_const).max continuous_const⟩
    let P (n : ℕ) : Measure (GaussianArraySpace n (p n) (q n)) := Measure.pi fun _ ↦ gaussianReal 0 1
    let W (n : ℕ) (z : GaussianArraySpace n (p n) (q n)) : Matrix (Fin n) (Fin (p n) ⊕ Fin (q n)) ℝ :=
      fun i j ↦ z (i,j)
    TendsToZeroInProbability P (fun n z ↦ bulkRootOrdinaryIntegral n (W n z) x y f) := by
  intro e f P W ε hε
  let M := gaussianDesignBound (g+k+1) 1
  let U := max x y + M^2
  have hU : 0 < U := add_pos_of_pos_of_nonneg (hx.trans_le (le_max_left ..)) (sq_nonneg M)
  have hd := gaussian_array_design_bound p q hg hk hp hq
  have hm := bulkRootExcess_tendsto_of_traces P W hg hk hx hy hp hq
    (fun s hs ↦ gaussian_bulkResolventTraces_tendsto_exterior P W
      (.of_forall fun _ ↦ HasLaw.id) hg hk hx hy hs hp hq (bulkRowCount_div_tendsto_one false))
    (ε/U) (div_pos hε hU)
  have hlim := hd.add hm
  rw [zero_add] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
  intro n
  refine (measure_mono (t := _ ∪ _) ?_).trans (measure_union_le _ _)
  intro z hz
  by_cases hW : (Real.sqrt n)⁻¹ * ‖W n z‖ ≤ M
  · right
    let d j := selectedRidgeRoot x y j (bulkGram n (W n z))
    let v j := selectedRidgeDirection x y j (bulkGram n (W n z))
    let w j := blockSpectralWeight n Sum.inl (v j) + blockSpectralWeight n Sum.inr (v j)
    have hpos (j) : 0 ≤ f (d j) := le_max_right _ _
    have hA : 0 ≤ (∑ j, f (d j))/(n:ℝ) := div_nonneg (Finset.sum_nonneg fun j _ ↦ hpos j) (Nat.cast_nonneg _)
    change ε ≤ |(∑ j, f (d j))/(n:ℝ)| at hz
    rw [abs_of_nonneg hA] at hz
    change ε/U ≤ |∑ j, w j * f (d j)|
    apply le_trans _ (le_abs_self _)
    calc
      ε/U ≤ ((∑ j, f (d j))/n)/U := div_le_div_of_nonneg_right hz hU.le
      _ = ∑ j, (1/U/n) * f (d j) := by rw [← Finset.mul_sum]; ring
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (bulkSpectralWeight_sum_lower n (W n z) hx hy hW j) (hpos j)
  · exact Or.inl (lt_of_not_ge hW)

/-- On canonical arrays with independent standard Gaussian entries, the number
of noise roots above e+η divided by n tends to zero in probability. -/
theorem standardGaussian_noise_root_count_above_edge {g k x y : ℝ} (p q : ℕ → ℕ)
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) {η : ℝ} (hη : 0 < η) :
    let e := (candidateEdgeValues g k (x,y)).1
    TendsToZeroInProbability
      (fun n ↦ Measure.pi fun _ : Fin n × (Fin (p n) ⊕ Fin (q n)) ↦ gaussianReal 0 1)
      (fun n z ↦ bulkRootCountDiv n (fun i j ↦ z (i,j)) x y (e+η)) := by
  classical
  intro e ε hε
  let P (n : ℕ) : Measure (GaussianArraySpace n (p n) (q n)) := Measure.pi fun _ ↦ gaussianReal 0 1
  let f : C(ℝ,ℝ) := ⟨fun a ↦ max (a-e) 0, (continuous_id.sub continuous_const).max continuous_const⟩
  have h := ordinary_cutoff_tendsto p q hg hk hx hy hp hq (η*ε) (mul_pos hη hε)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  intro z hz
  let W : Matrix (Fin n) (Fin (p n) ⊕ Fin (q n)) ℝ := fun i j ↦ z (i,j)
  let d j := selectedRidgeRoot x y j (bulkGram n W)
  let A := Finset.univ.filter fun j ↦ e+η < d j
  change ε ≤ |(A.card : ℝ)/n| at hz
  rw [abs_of_nonneg (by positivity : 0 ≤ (A.card : ℝ)/n)] at hz
  change η*ε ≤ |(∑ j, f (d j))/n|
  apply le_trans _ (le_abs_self _)
  calc
    η*ε ≤ η*((A.card:ℝ)/n) := mul_le_mul_of_nonneg_left hz hη.le
    _ = (∑ _j ∈ A, η)/(n:ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := div_le_div_of_nonneg_right ((Finset.sum_le_sum fun j hj ↦
      (show η ≤ d j-e by have := (Finset.mem_filter.mp hj).2; linarith).trans (le_max_left _ _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun i _ _ ↦ le_max_right (d i-e) 0))) (Nat.cast_nonneg _)

/-- Ordinary weak spectral convergence together with norm convergence of a
single affine polynomial suffices to exclude every root above e+η. -/
theorem StandardGaussianRidgeWeakTraceAndAffineNorm.upperEdge {g k x y : ℝ}
    (h : StandardGaussianRidgeWeakTraceAndAffineNorm g k x y)
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    StandardGaussianRidgeNoiseUpperEdge g k x y := by
  intro p q hp hq η hη
  let e := (candidateEdgeValues g k (x,y)).1
  let f : C(ℝ,ℝ) := ⟨fun a ↦ max (a-e) 0, (continuous_id.sub continuous_const).max continuous_const⟩
  let P (n : ℕ) : Measure (GaussianArraySpace n (p n) (q n)) := Measure.pi fun _ ↦ gaussianReal 0 1
  let W (n : ℕ) (z : GaussianArraySpace n (p n) (q n)) (i : Fin n) (j : Fin (p n) ⊕ Fin (q n)) := z (i,j)
  obtain ⟨ν,htr,hop⟩ := h p q hp hq
  let μ := (ν : Measure (Icc (-1 : ℝ) 1))
  have hzero : (∫ a, f (a:ℝ) ∂μ) = 0 := limit_zero_of_two_comparisons P
    (fun n z ↦ bulkRootOrdinaryIntegral n (W n z) x y f)
    (ordinary_cutoff_tendsto p q hg hk hx hy hp hq) (htr f)
  have hf : Continuous (fun a : Icc (-1:ℝ) 1 ↦ f (a:ℝ)) := f.continuous.comp continuous_subtypeVal
  have hae : (fun a : Icc (-1:ℝ) 1 ↦ f (a:ℝ)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ le_max_right _ _)
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hzero
  let aff : C(ℝ,ℝ) := ⟨fun a ↦ 1+a, continuous_const.add continuous_id⟩
  let L := (eLpNorm (fun a : Icc (-1:ℝ) 1 ↦ aff (a:ℝ)) ∞ μ).toReal
  have he : 0 < e := (candidateEdgeValues_spec (p := (x,y)) hg hk hx hy).1.1
  have hf' : Continuous (fun a : Icc (-1:ℝ) 1 ↦ aff (a:ℝ)) := aff.continuous.comp continuous_subtypeVal
  have hL : L ≤ 1+e := by
    dsimp only [L]
    rw [eLpNorm_exponent_top hf'.aestronglyMeasurable]
    have hb : ∀ᵐ a : Icc (-1:ℝ) 1 ∂μ, ‖aff (a:ℝ)‖ ≤ 1+e := by
      filter_upwards [hae] with a ha
      change max ((a:ℝ)-e) 0 = 0 at ha
      have hr := (le_max_left ((a:ℝ)-e) 0).trans ha.le
      change |1+(a:ℝ)| ≤ 1+e
      rw [abs_of_nonneg (by linarith [a.property.1] : 0 ≤ 1+(a:ℝ))]
      linarith
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hb)).trans_eq
      (ENNReal.toReal_ofReal (by linarith))
  change TendsToZeroInProbability P (fun n z ↦ bulkRootTestNorm n (W n z) x y aff - L) at hop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hop η hη) (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  rintro z ⟨j,hj⟩
  let d := selectedRidgeRoot x y j (bulkGram n (W n z))
  have hd : e+η < d := hj
  have hsup : ‖aff d‖₊ ≤ (Finset.univ.sup fun a ↦
      ‖aff (selectedRidgeRoot x y a (bulkGram n (W n z)))‖₊) :=
    Finset.le_sup (f := fun a ↦ ‖aff (selectedRidgeRoot x y a (bulkGram n (W n z)))‖₊)
      (Finset.mem_univ j)
  have hmax : ‖aff d‖ ≤ bulkRootTestNorm n (W n z) x y aff := NNReal.coe_le_coe.mpr hsup
  have hraw : 1+d ≤ bulkRootTestNorm n (W n z) x y aff := (le_abs_self (aff d)).trans hmax
  change η ≤ |bulkRootTestNorm n (W n z) x y aff - L|
  apply le_trans _ (le_abs_self _)
  linarith

end Papers.arxiv_2612_50207.SphericalDesign
