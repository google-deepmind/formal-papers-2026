/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.LearnBridgeOperatorProduct
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two-variable bound in the proof of S46

A short trigonometric polynomial suffices for the factor two on the matrix
of inner products. Its first harmonic pays for the estimate. The other
harmonics keep the test bounded and have the same sign in the covariance.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped RealInnerProductSpace Topology
noncomputable section

namespace QuantumLearning.ProductTest.Harmonics

private def mix (a b c : ℝ) := (75/64) * a + (25/128) * b + (3/128) * c

private theorem polynomial (s : ℝ) (h : s ≤ 1) :
    (15*s - 10*s^3 + 3*s^5)/8 ≤ 1 := by
  have hp : 0 ≤ 3*s^2 + 9*s + 8 := by nlinarith [sq_nonneg (2*s+3)]
  have hq := mul_nonneg (pow_nonneg (sub_nonneg.mpr h) 3) hp
  linarith only [hq]

private theorem amplitude (t : ℝ) :
    |mix (Real.sin t) (Real.sin (3*t)) (Real.sin (5*t))| ≤ 1 := by
  have h := Real.two_mul_sin_mul_cos (3*t) (2*t)
  rw [show 3*t-2*t=t by ring, show 3*t+2*t=5*t by ring,
      Real.sin_three_mul, Real.cos_two_mul_eq_one_sub] at h
  have eq : mix (Real.sin t) (Real.sin (3*t)) (Real.sin (5*t)) =
      (15*Real.sin t - 10*Real.sin t^3 + 3*Real.sin t^5)/8 := by
    unfold mix
    rw [Real.sin_three_mul]
    linarith only [h]
  rw [eq, abs_le]
  refine ⟨?_, polynomial _ (Real.sin_le_one _)⟩
  linarith only [polynomial (-Real.sin t) (neg_le.mp (Real.neg_one_le_sin _))]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def wave (u : E) (k : ℝ) (g : E) := Real.sin ⟪g, k • u⟫
private def probe (u : E) (g : E) := mix (wave u 1 g) (wave u 3 g) (wave u 5 g)

private theorem probe_bound (u g : E) : |probe u g| ≤ 1 := by
  simp only [probe, wave, real_inner_smul_right, one_mul]
  exact amplitude _

private theorem probe_cont (u : E) : Continuous (probe u) := by
  unfold probe mix wave
  fun_prop

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem wave_int (u v : E) (k l : ℝ) :
    Integrable (fun g => wave u k g * wave v l g) (stdGaussian E) := by
  apply Integrable.of_bound (by unfold wave; fun_prop) 1
  filter_upwards with g
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
    (Real.abs_sin_le_one _)

private theorem wave_formula (u v : E) (k l : ℝ) :
    (∫ g, wave u k g * wave v l g ∂stdGaussian E) =
      Real.exp (-(‖k • u‖^2+‖l • v‖^2)/2) * Real.sinh ((k*l) * ⟪u,v⟫) := by
  let a := k • u
  let b := l • v
  have he (g : E) : wave u k g * wave v l g =
      (1/2:ℝ) * (Real.cos ⟪g,a-b⟫ - Real.cos ⟪g,a+b⟫) := by
    rw [inner_sub_right,inner_add_right,← Real.two_mul_sin_mul_sin]
    change Real.sin ⟪g,a⟫ * Real.sin ⟪g,b⟫ = _
    ring
  have hp : (k*l) * ⟪u,v⟫ = ⟪a,b⟫ := by
    rw [show a = k • u from rfl, show b = l • v from rfl,
      real_inner_smul_left, real_inner_smul_right, mul_assoc]
  simp_rw [he]
  rw [integral_const_mul, integral_sub (cos_int _) (cos_int _),
    expected_cos, expected_cos, norm_sub_sq_real, norm_add_sq_real, hp, Real.sinh_eq,
    ← mul_div_assoc, mul_sub (Real.exp _), ← Real.exp_add, ← Real.exp_add]
  change 1/2 * (Real.exp (-(‖a‖^2-2*⟪a,b⟫+‖b‖^2)/2) -
      Real.exp (-(‖a‖^2+2*⟪a,b⟫+‖b‖^2)/2)) =
    (Real.exp (-(‖a‖^2+‖b‖^2)/2+⟪a,b⟫) -
      Real.exp (-(‖a‖^2+‖b‖^2)/2 + -⟪a,b⟫))/2
  ring_nf

private def value (u v : E) (f g : E → ℝ) :=
  ⟪u,v⟫ * ∫ z, f z * g z ∂stdGaussian E

private theorem wave_positive (u v : E) {k l : ℝ} (hk : 0 < k) (hl : 0 < l) :
    0 ≤ value u v (wave u k) (wave v l) := by
  unfold value
  rw [wave_formula, mul_left_comm]
  apply mul_nonneg (Real.exp_pos _).le
  apply nonneg_of_mul_nonneg_right _ (mul_pos hk hl)
  rw [← mul_assoc]
  exact (sq_nonneg _).trans (self_sinh _)

private theorem leading {u v : E} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ⟪u,v⟫^2 ≤ 2 * (75/64)^2 * value u v (wave u 1) (wave v 1) := by
  have he : 1 ≤ 2 * (75/64:ℝ)^2 * Real.exp (-(‖u‖^2+‖v‖^2)/2) := by
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul]
    have hs : (‖u‖^2+‖v‖^2)/2 ≤ 1 := by
      nlinarith [norm_nonneg u,norm_nonneg v]
    exact (Real.exp_le_exp.mpr hs).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  unfold value
  rw [wave_formula, one_smul, one_smul, one_mul, one_mul, mul_left_comm ⟪u,v⟫, ← mul_assoc]
  exact (self_sinh _).trans (le_mul_of_one_le_left
    ((sq_nonneg _).trans (self_sinh _)) he)


omit [BorelSpace E] in
private theorem value_comm (u v : E) (f g : E → ℝ) : value u v f g = value v u g f := by
  unfold value
  rw [real_inner_comm]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)

omit [BorelSpace E] in
private theorem probe_split (u v : E) (g : E → ℝ)
    (hi : ∀ k, Integrable (fun z => wave u k z * g z) (stdGaussian E)) :
    value u v (probe u) g = mix (value u v (wave u 1) g) (value u v (wave u 3) g)
      (value u v (wave u 5) g) := by
  unfold value probe mix
  simp_rw [add_mul, mul_assoc]
  have h₁₂ : Integrable (fun z => 75/64 * (wave u 1 z * g z) +
      25/128 * (wave u 3 z * g z)) (stdGaussian E) :=
    ((hi 1).const_mul (75/64)).add ((hi 3).const_mul (25/128))
  rw [integral_add h₁₂ ((hi 5).const_mul (3/128)),
    integral_add ((hi 1).const_mul (75/64)) ((hi 3).const_mul (25/128)),
    integral_const_mul, integral_const_mul, integral_const_mul]
  ring

private theorem probe_wave (u v : E) {k : ℝ} (hk : 0 < k) :
    (75/64) * value u v (wave u 1) (wave v k) ≤ value u v (probe u) (wave v k) := by
  rw [probe_split u v _ (fun i => wave_int u v i k)]
  unfold mix
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (wave_positive u v (by norm_num) hk)))
    (mul_nonneg (by norm_num) (wave_positive u v (by norm_num) hk))

private theorem covariance {u v : E} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ⟪u,v⟫^2 ≤ 2 * value u v (probe u) (probe v) := by
  have hi (k : ℝ) : Integrable (fun z => wave v k z * probe u z) (stdGaussian E) := by
    apply Integrable.of_bound (by unfold wave; exact
      ((by fun_prop : Continuous (fun z => Real.sin ⟪z,k • v⟫)).mul
        (probe_cont u)).aestronglyMeasurable) 1
    filter_upwards with g
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
      (probe_bound _ _)
  have hm (k : ℝ) (hk : 0 < k) :
      (75/64) * value u v (wave u 1) (wave v k) ≤ value v u (wave v k) (probe u) := by
    rw [value_comm v u]
    exact probe_wave _ _ hk
  have hp (k : ℝ) (hk : 0 < k) : 0 ≤ value v u (wave v k) (probe u) :=
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 75/64)
      (wave_positive u v (by norm_num) hk)).trans (hm k hk)
  rw [value_comm, probe_split _ _ _ hi, mix]
  linarith only [leading hu hv, hm 1 (by norm_num), hp 3 (by norm_num), hp 5 (by norm_num)]


end QuantumLearning.ProductTest.Harmonics

namespace QuantumLearning.ProductTest.Harmonics

variable {X Y E : Type*} [Fintype X] [Fintype Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : X → E} {b : Y → E} {c : ℝ}

private theorem finite_test [FiniteDimensional ℝ E] (P : Law X) (Q : Law Y)
    (ha : ∀ x, ‖a x‖ ≤ 1) (hb : ∀ y, ‖b y‖ ≤ 1)
    (hc : ∀ (f : X → ℝ) (g : Y → ℝ),
      (∀ x, |f x| ≤ 1) → (∀ y, |g y| ≤ 1) →
      P.avg (fun x => Q.avg (fun y => ⟪a x, b y⟫ * (f x * g y))) ≤ c) :
    energy P Q a b ≤ 2 * c := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let F : E → X × Y → ℝ := fun z p => probe (a p.1) z * probe (b p.2) z
  have hi : Integrable F (stdGaussian E) := by
    refine integrable_pi_iff.mpr fun p => Integrable.of_bound
      ((probe_cont _).mul (probe_cont _)).aestronglyMeasurable 1 ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (probe_bound _ _)).trans (probe_bound _ _)
  obtain ⟨m, z, w, hw, hs, he⟩ := Block.Cubature.quadrature hi
  let R : Law (Fin m) := ⟨w, hw, hs⟩
  let f := fun (i : Fin m) x => probe (a x) (z i)
  let g := fun (i : Fin m) y => probe (b y) (z i)
  have h (x : X) (y : Y) : R.avg (fun i => f i x * g i y) =
      ∫ t, probe (a x) t * probe (b y) t ∂stdGaussian E := by
    let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X × Y => ℝ) (x,y)
    have hh := congrArg L he
    rw [map_sum, ← L.integral_comp_comm hi] at hh
    simp only [map_smul] at hh
    exact hh
  have ht := R.upper (f := fun i =>
    P.avg (fun x => Q.avg (fun y => ⟪a x,b y⟫ * (f i x * g i y))))
      (fun i => hc _ _ (fun _ => probe_bound _ _) (fun _ => probe_bound _ _))
  rw [R.comm] at ht
  simp_rw [R.comm Q, R.left, h] at ht
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
  rw [← P.left]
  apply P.mono
  intro x
  rw [← Q.left]
  exact Q.mono (fun y => covariance (ha x) (hb y))

/-- The bilinear estimate of D257, for all finite marginal laws, including zero-mass atoms. -/
theorem bilinear_two (P : Law X) (Q : Law Y)
    (ha : ∀ x, ‖a x‖ ≤ 1) (hb : ∀ y, ‖b y‖ ≤ 1)
    (hc : ∀ (f : X → ℝ) (g : Y → ℝ),
      (∀ x, |f x| ≤ 1) → (∀ y, |g y| ≤ 1) →
      P.avg (fun x => Q.avg (fun y => ⟪a x, b y⟫ * (f x * g y))) ≤ c) :
    energy P Q a b ≤ 2 * c := by
  let V := Submodule.span ℝ (Set.range a ∪ Set.range b)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ
    ((Set.finite_range _).union (Set.finite_range _))
  let a' : X → V := fun x => ⟨a x, Submodule.subset_span (Or.inl (Set.mem_range_self x))⟩
  let b' : Y → V := fun y => ⟨b y, Submodule.subset_span (Or.inr (Set.mem_range_self y))⟩
  exact finite_test (a := a') (b := b') P Q ha hb hc

private theorem cube_two {Y : Fin 2 → Type*} [∀ i, Fintype (Y i)] {Q : ∀ i, Law (Y i)}
    {F : (∀ i, Y i) → ℝ} {a : Y 0 → E} {b : (∀ i : Fin 1, Y i.succ) → E}
    (ht : Tested Q F c) (h : ∀ x y, F (Fin.cons x y) = ⟪a x,b y⟫)
    (ha : ∀ x, ‖a x‖ ≤ 1) (hb : ∀ y, ‖b y‖ ≤ 1) :
    (cube Q).avg (fun z => (F z)^2) ≤ 2 * c := by
  rw [split_energy Q h]
  apply bilinear_two _ _ ha hb
  intro f g hf hg
  obtain ⟨g', hg', rfl⟩ := one_test hg
  have hh := ht.cons hf hg'
  simp_rw [h] at hh
  exact hh

end QuantumLearning.ProductTest.Harmonics

namespace QuantumLearning.ProductTest.Harmonics

variable {X : Fin 2 → Type*} [∀ i, MeasurableSpace (X i)]
    {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)]
    {A : Chain X E} {v : E 0} {w : E 2}

private theorem labeled_two (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (ha : Contracts A) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (L : Labels X) :
    squareMean μ (labeled A v w L) ≤ 2 * iota μ (labeled A v w L) := by
  let F := coefficient (restrictChain A L) v w
  have hi : Integrable (fun x => F (encode L x)) (Measure.pi μ) :=
    unit_integrable (labeled_measurable _ _ _ _) (labeled_unit ha hv hw L)
  unfold squareMean labeled
  rw [push μ L (fun y => (F y)^2)]
  have hA := restrict_contract ha L
  exact cube_two (label_test L F hi) (coefficient_cons (restrictChain A L) v w)
    (first_small hA hv) (run_bound (A := rest (restrictChain A L)) (fun i => hA i.succ) hw)

/-- The two-coordinate estimate on the independent probability spaces in S46. -/
theorem product_two (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (ha : Contracts A) (hm : pointwise A) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    squareMean μ (coefficient A v w) ≤ 2 * iota μ (coefficient A v w) := by
  obtain ⟨L, hL⟩ := coefficient_approx ha hm v w
  let G := fun k => labeled A v w (L k)
  let F := coefficient A v w
  have hG (k : ℕ) : Measurable (G k) := labeled_measurable _ _ _ _
  have hU (k : ℕ) : ∀ x, |G k x| ≤ 1 := labeled_unit ha hv hw _
  have hF : Measurable F := measurable_coefficient ha hm _ _
  have hV : ∀ x, |F x| ≤ 1 := coefficient_unit ha hv hw
  have hI : Integrable F (Measure.pi μ) := unit_integrable hF hV
  have hT : ∀ x, Tendsto (fun k => G k x) atTop (𝓝 (F x)) := hL
  have h₁ := squareMean_limit μ hG hU hT
  have h₂ := (tendsto_const_nhds (x := iota μ F)).add (difference_limit μ hG hU hF hV hT)
  rw [add_zero] at h₂
  apply le_of_tendsto_of_tendsto' h₁ (tendsto_const_nhds.mul h₂)
  intro k
  have hi : Integrable (G k) (Measure.pi μ) := unit_integrable (hG k) (hU k)
  exact (labeled_two μ ha hv hw (L k)).trans
    (mul_le_mul_of_nonneg_left (iota_sub hI hi) (by norm_num))

end QuantumLearning.ProductTest.Harmonics
end

end Papers.quantum_learning_and_measurement
