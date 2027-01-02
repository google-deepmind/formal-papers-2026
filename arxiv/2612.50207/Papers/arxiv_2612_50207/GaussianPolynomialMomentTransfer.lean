/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianNoiseEdge
public import Papers.arxiv_2612_50207.DeterministicBlockConvergence
import Mathlib.Tactic

/-! # From ambient Gaussian polynomial limits to moments of the noise pencil -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix MeasureTheory ProbabilityTheory Set Polynomial
open scoped Topology Matrix.Norms.L2Operator

/-- Independent coordinates indexing a symmetric Gaussian matrix. -/
abbrev GOENoiseCoordinates (n p q : ℕ) := Sym2 (NoiseBlockIndex n p q) → ℝ
/-- Entries of the rectangular Gaussian matrix for both views. -/
abbrev StandardNoiseCoordinates (n p q : ℕ) := (Fin n × (Fin p ⊕ Fin q)) → ℝ

/-- Product law of the independent Gaussian coordinates of a normalized GOE matrix. -/
noncomputable abbrev goeNoiseMeasure (n p q : ℕ) : Measure (GOENoiseCoordinates n p q) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

/-- The ordinary feature matrix C−sB in the two off-diagonal GOE corners. -/
noncomputable def goeDifferenceMatrix {n p q : ℕ} (x y s : ℝ)
    (z : GOENoiseCoordinates n p q) :=
  -bulkShiftedPencil n (noiseFromCorners (normalizedGaussianSymmetric z)) x y s

/-- Zero extension from feature coordinates to the common GOE space. -/
abbrev padNoiseFeature (n : ℕ) {p q : ℕ} (H : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) :=
  fromBlocks (0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) 0 0 H

/-- Polynomial data on a GOE matrix. Traces use the full GOE dimension,
including both copies of the sample coordinates. Only positive powers are required. -/
def GaussianAmbientTranslatedLimits (g k x y : ℝ) : Prop :=
  ∀ p q : ℕ → ℕ, Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g) →
    Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k) → ∀ s > (0:ℝ),
    let P := fun n ↦ goeNoiseMeasure n (p n) (q n)
    let H := fun n (z : GOENoiseCoordinates n (p n) (q n)) ↦ goeDifferenceMatrix x y s z
    ∃ M > (0:ℝ), ∃ (L : ℝ) (b : ℕ → ℝ),
      Tendsto (fun n ↦ P n {z | M < ‖padNoiseFeature n (H n z)‖}) atTop (𝓝 0) ∧
      (∀ j, 0 ≤ b j) ∧
      (∀ j > 0, TendsToZeroInProbability P (fun n z ↦
        (padNoiseFeature n ((M • 1 + H n z)^j)).trace /
          (Fintype.card (NoiseBlockIndex n (p n) (q n)) : ℝ) - b j)) ∧
      Tendsto (fun j : ℕ ↦ (b j)^((j:ℝ)⁻¹)) atTop (𝓝 L) ∧
      ∀ h > 0, Tendsto (fun n ↦ P n {z | L+h < ‖padNoiseFeature n (M • 1 + H n z)‖})
        atTop (𝓝 0)

private noncomputable abbrev canonMeasure (n p q : ℕ) : Measure (StandardNoiseCoordinates n p q) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

private noncomputable abbrev toCorners {n p q : ℕ} (z : GOENoiseCoordinates n p q)
    (a : Fin n × (Fin p ⊕ Fin q)) := noiseFromCorners (normalizedGaussianSymmetric z) a.1 a.2

private noncomputable abbrev diffOnArray {n p q : ℕ} (x y s : ℝ)
    (z : StandardNoiseCoordinates n p q) :=
  -bulkShiftedPencil n (fun i l ↦ z (i,l)) x y s

private theorem array_corners {n p q : ℕ} (x y s : ℝ) (z : GOENoiseCoordinates n p q) :
    diffOnArray x y s (toCorners z) = goeDifferenceMatrix x y s z := by
  unfold diffOnArray goeDifferenceMatrix toCorners
  rfl

private theorem difference_measurable (n p q : ℕ) (x y s : ℝ) :
    Measurable (diffOnArray (n := n) (p := p) (q := q) x y s) := by
  have hm : Measurable (fun Z : Matrix (Fin n) (Fin p ⊕ Fin q) ℝ ↦
      bulkShiftedPencil n Z x y s) := by
    apply Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    cases i <;> cases j <;>
      simp [bulkShiftedPencil, bulkGram, ridgeMatrix, ridgeCrossMatrix, toBlocks₁₁, toBlocks₂₂,
        toBlocks₁₂, toBlocks₂₁, Matrix.mul_apply, smul_eq_mul] <;> fun_prop
  exact hm.neg.comp (show Measurable (fun (z : StandardNoiseCoordinates n p q) i l ↦ z (i,l)) by
    fun_prop)

private theorem tail_transfer {p q : ℕ → ℕ}
    (B : ∀ n, Set (StandardNoiseCoordinates n (p n) (q n))) (hm : ∀ n, MeasurableSet (B n))
    (h : Tendsto (fun n ↦ goeNoiseMeasure n (p n) (q n) (toCorners ⁻¹' B n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ canonMeasure n (p n) (q n) (B n)) atTop (𝓝 0) := by
  apply h.congr
  intro n
  exact (canonicalGOE_noise_law (m := n) (p := p n) (q := q n)).measure_eq (hm n)

private theorem polynomial_trace_power (n : ℕ) {p q r : ℕ}
    (W : Matrix (Fin r) (Fin p ⊕ Fin q) ℝ) (x y s M : ℝ) (j : ℕ) :
    ((M • 1 + -bulkShiftedPencil n W x y s)^j).trace =
      ∑ i, (M+bulkDifferenceEigenvalue n W x y s i)^j := by
  have H := bulkDifferenceEigenvalue_polynomial_trace n W x y s ((C M+X)^j)
  rw [map_pow, aeval_add, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one] at H
  simp_rw [eval_pow, eval_add, eval_C, eval_X] at H
  exact H

private theorem abs_eigenvalue_le (n : ℕ) {p q r : ℕ}
    (W : Matrix (Fin r) (Fin p ⊕ Fin q) ℝ) (x y s M : ℝ)
    (i : Fin (Fintype.card (Fin p ⊕ Fin q))) :
    |M+bulkDifferenceEigenvalue n W x y s i| ≤ ‖M • 1 + -bulkShiftedPencil n W x y s‖ := by
  have hd := (Nat.zero_le (i : ℕ)).trans_lt i.isLt
  have he := bulkDifferenceEigenvalue_polynomial_norm n W x y s (C M+X) hd
  simp [Algebra.algebraMap_eq_smul_one] at he
  rw [he]
  exact le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)

private theorem probability_div_denom {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {U : ∀ n, Ω n → ℝ} {c : ℕ → ℝ} {b α : ℝ}
    (ha : 0 < α) (hc : Tendsto c atTop (𝓝 α))
    (h : TendsToZeroInProbability P (fun n z ↦ U n z-b)) :
    TendsToZeroInProbability P (fun n z ↦ U n z / c n-b/α) := by
  intro ε hε
  have hcont : ContinuousAt (fun v : ℝ × ℝ ↦ v.1 / v.2) (b, α) :=
    continuousAt_fst.div continuousAt_snd ha.ne'
  obtain ⟨δ,hδ,H⟩ := Metric.continuousAt_iff.mp hcont ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h δ hδ)
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [(Metric.tendsto_nhds.mp hc) δ hδ] with n hn
  apply measure_mono
  intro z hz
  by_contra hfar
  have hnear : |U n z-b| < δ := lt_of_not_ge hfar
  have hdist : dist (U n z,c n) (b,α) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hnear,hn⟩
  exact (not_lt_of_ge hz) (H hdist)

private theorem rescaled_moment_roots {a : ℕ → ℝ} {α L : ℝ}
    (ha : ∀ j, 0 ≤ a j) (hα : 0 < α)
    (h : Tendsto (fun j : ℕ ↦ (a j)^((j:ℝ)⁻¹)) atTop (𝓝 L)) :
    Tendsto (fun j : ℕ ↦ (if j = 0 then 1 else a j/α)^((j:ℝ)⁻¹)) atTop (𝓝 L) := by
  have hi : Tendsto (fun j : ℕ ↦ (j:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun j : ℕ ↦ α^((j:ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuous_const_rpow hα.ne').continuousAt.tendsto.comp hi
  have hh := h.div hden one_ne_zero
  rw [div_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
  simp [hj.ne', Real.div_rpow (ha j) hα.le]

private theorem padded_trace {n p q : ℕ} (H : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) :
    (padNoiseFeature n H).trace = H.trace := by
  change (∑ i : NoiseBlockIndex n p q, _) = _
  rw [Fintype.sum_sum_type]
  simp [Matrix.trace, Matrix.diag]

private theorem norm_tail_to_eigenvalues (p q : ℕ → ℕ) {x y s M t : ℝ}
    (h : Tendsto (fun n ↦ goeNoiseMeasure n (p n) (q n) {z |
      t < ‖padNoiseFeature n (M • 1 + goeDifferenceMatrix x y s z)‖}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ canonMeasure n (p n) (q n) {z | ∃ i,
      t < |M+bulkDifferenceEigenvalue n (fun a b ↦ z (a,b)) x y s i|}) atTop (𝓝 0) := by
  let B (n : ℕ) := {z : StandardNoiseCoordinates n (p n) (q n) |
    t < ‖M • 1 + diffOnArray x y s z‖}
  have hgoe : Tendsto (fun n ↦ goeNoiseMeasure n (p n) (q n) (toCorners ⁻¹' B n)) atTop (𝓝 0) := by
    apply h.congr
    intro n
    congr 1
    ext z
    change (t < ‖padNoiseFeature n (M • 1 + goeDifferenceMatrix x y s z)‖) ↔
      t < ‖M • 1 + diffOnArray x y s (toCorners z)‖
    rw [norm_featurePadding, array_corners]
  have hc := tail_transfer B (fun n ↦ measurableSet_lt measurable_const
    ((measurable_const.add (difference_measurable n (p n) (q n) x y s)).norm)) hgoe
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  rintro z ⟨i,hi⟩
  exact hi.trans_le (abs_eigenvalue_le n (fun a b ↦ z (a,b)) x y s M i)

/-- Removing the zero padding changes the normalization of each positive
trace moment by the limiting fraction of feature coordinates. The jth root
of this constant tends to one. The exact law of the two Gaussian corners
then gives all the required moments and norm tails in the rectangular model. -/
theorem GaussianAmbientTranslatedLimits.shiftedPencilMoments {g k x y : ℝ}
    (h : GaussianAmbientTranslatedLimits g k x y) (hg : 0 < g) (hk : 0 < k) :
    StandardGaussianShiftedPencilMoments g k x y := by
  classical
  intro p q hp hq s hs
  obtain ⟨M,hM,L,b,hbound,hb,htr,hroot,hnorm⟩ := h p q hp hq s hs
  let d (n : ℕ) := Fintype.card (Fin (p n) ⊕ Fin (q n))
  let N (n : ℕ) := Fintype.card (NoiseBlockIndex n (p n) (q n))
  let α := (g+k)/(2+g+k)
  have hf := noiseFeatureFraction_tendsto p q hg hk hp hq false
  have hα : 0 < α := hf.1
  have hc : Tendsto (fun n ↦ (d n : ℝ)/(N n : ℝ)) atTop (𝓝 α) := by
    simpa only [d, N, NoiseBlockIndex, Fintype.card_sum, Fintype.card_fin, Nat.cast_add,
      bulkRowCount, Bool.false_eq_true, ite_false] using hf.2
  have hpositive := hc.eventually_const_lt hα
  let a (j : ℕ) := if j = 0 then 1 else b j/α
  refine ⟨M,hM,L,a, ?_, ?_, ?_, rescaled_moment_roots hb hα hroot, ?_⟩
  · have hh := norm_tail_to_eigenvalues p q (M := 0) (t := M) (x := x) (y := y) (s := s)
      (by simpa only [zero_smul,zero_add] using hbound)
    simpa only [zero_add] using hh
  · intro j
    dsimp only [a]
    split_ifs <;> first | exact zero_le_one | exact div_nonneg (hb j) hα.le
  · intro j
    by_cases hj : j = 0
    · subst j
      intro ε hε
      apply tendsto_const_nhds.congr'
      filter_upwards [hpositive] with n hpos
      have hd : (d n : ℝ) ≠ 0 := fun he ↦ by simp [he] at hpos
      change 0 = canonMeasure n (p n) (q n) {z | ε ≤
        |(∑ i, (M+bulkDifferenceEigenvalue n (fun a b ↦ z (a,b)) x y s i)^0) / (d n : ℝ) - a 0|}
      have hone (z : StandardNoiseCoordinates n (p n) (q n)) :
          (∑ i, (M+bulkDifferenceEigenvalue n (fun a b ↦ z (a,b)) x y s i)^0) = (d n : ℝ) := by
        simp [d]
      simp only [hone, div_self hd, a, ite_eq_left rfl, sub_self, abs_zero, hε.not_ge,
        Set.ofPred_false, measure_empty]
    · let U (n : ℕ) (z : StandardNoiseCoordinates n (p n) (q n)) :=
        ((M • 1 + diffOnArray x y s z)^j).trace/(N n : ℝ)
      have hsignal : TendsToZeroInProbability (fun n ↦ canonMeasure n (p n) (q n))
          (fun n z ↦ U n z-b j) := by
        intro ε hε
        refine tail_transfer (fun n ↦ {z | ε ≤ |U n z-b j|}) (fun n ↦ ?_) ?_
        · have hm := difference_measurable n (p n) (q n) x y s
          have hT : Measurable (fun z : StandardNoiseCoordinates n (p n) (q n) ↦
              ((M • 1 + diffOnArray x y s z)^j).trace) := by
            fun_prop
          simpa only [Real.norm_eq_abs] using measurableSet_le (measurable_const (a := ε))
            (((hT.div_const (N n : ℝ)).sub_const (b j)).norm)
        · apply (htr j (Nat.pos_of_ne_zero hj) ε hε).congr
          intro n
          congr 1
          ext z
          change (ε ≤ |(padNoiseFeature n ((M • 1 + goeDifferenceMatrix x y s z)^j)).trace /
            (N n : ℝ) - b j|) ↔ ε ≤ |((M • 1 + diffOnArray x y s (toCorners z))^j).trace /
            (N n : ℝ) - b j|
          rw [padded_trace, array_corners]
      have hres := probability_div_denom hα hc hsignal
      intro ε hε
      apply (hres ε hε).congr'
      filter_upwards [hpositive] with n hpos
      have hN : (N n : ℝ) ≠ 0 := fun he ↦ by simp [he] at hpos
      congr 1
      ext z
      simp only [Set.mem_ofPred_eq, U, a, ite_eq_right hj, div_div_div_cancel_right₀ hN,
        diffOnArray]
      exact Iff.of_eq (congrArg (fun r : ℝ ↦ ε ≤ |r/(d n : ℝ)-b j/α|)
        (polynomial_trace_power n (p := p n) (q := q n) (r := n)
          (fun i l ↦ z (i,l)) x y s M j))
  · intro t ht
    exact norm_tail_to_eigenvalues p q (hnorm t ht)

end Papers.arxiv_2612_50207.SphericalDesign
