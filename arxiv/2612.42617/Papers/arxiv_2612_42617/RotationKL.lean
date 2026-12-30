/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.GaussianDesignKL

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Module

/-!
# The design KL for the plane rotations used in the lower bound
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open scoped ENNReal

namespace Papers.arxiv_2612_42617

variable {p : ℕ}

private theorem sum_pairs_lt {ι : Type*} [LinearOrder ι]
    (T : Finset ι) (f : ι → ι → ℝ) (hf : ∀ i, f i i = 0) :
    (∑ i ∈ T, ∑ j ∈ T, f i j) = ∑ i ∈ T, ∑ j ∈ T.filter (i < ·), (f i j + f j i) := by
  have hsplit (i j : ι) : f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.not_gt]
    · simp [hf]
    · simp [hji, hji.not_gt]
  have hswap : (∑ i ∈ T, ∑ j ∈ T, if j < i then f i j else 0) =
      ∑ i ∈ T, ∑ j ∈ T, if i < j then f j i else 0 := Finset.sum_comm
  calc
    (∑ i ∈ T, ∑ j ∈ T, f i j) =
        (∑ i ∈ T, ∑ j ∈ T, if i < j then f i j else 0) +
        (∑ i ∈ T, ∑ j ∈ T, if j < i then f i j else 0) := by
      simp_rw [← Finset.sum_add_distrib, ← hsplit]
    _ = ∑ i ∈ T, ∑ j ∈ T.filter (i < ·), (f i j + f j i) := by
      rw [hswap, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i < j <;> simp [hij]

/-- Trace difference for any orthogonal rotation. The squared entries need not
be symmetric when neither axis is a coordinate vector. -/
theorem trace_rotated_diagonal {s : Fin p → ℝ} (hs : ∀ i, 0 < s i)
    {U : Covariance p} (hU : U * Uᵀ = 1) :
    ((diagonal s)⁻¹ * (U * diagonal s * Uᵀ)).trace - (p : ℝ) =
      ∑ i, ∑ j, (s j / s i - 1) * U i j ^ 2 := by
  have hsinv : (diagonal s)⁻¹ = diagonal (fun i => (s i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hs i).ne'
  have hrow (i : Fin p) : (∑ j, U i j ^ 2) = 1 := by
    simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq, pow_two] using
      congrArg (fun A : Covariance p => A i i) hU
  have hentry (i : Fin p) : (U * diagonal s * Uᵀ) i i = ∑ j, s j * U i j ^ 2 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_diagonal, transpose_apply]
    ring
  rw [hsinv, Matrix.trace]
  simp_rw [Matrix.diag_apply, Matrix.diagonal_mul, hentry, Finset.mul_sum]
  have hdim : (p : ℝ) = ∑ i : Fin p, ∑ j, U i j ^ 2 := by simp [hrow]
  rw [hdim, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [sub_mul, one_mul, div_eq_mul_inv]
  ring

private noncomputable def covarianceRatio {p : ℕ} (s : Fin p → ℝ) (i j : Fin p) : ℝ :=
  (s i - s j) ^ 2 / (s i * s j)

private theorem covarianceTerm_pair {s : Fin p → ℝ} (hs : ∀ i, 0 < s i)
    (U : Covariance p) {i j : Fin p} (hsq : U i j ^ 2 = U j i ^ 2) :
    (s j / s i - 1) * U i j ^ 2 + (s i / s j - 1) * U j i ^ 2 =
      covarianceRatio s i j * U i j ^ 2 := by
  rw [← hsq, ← add_mul]
  congr 1
  unfold covarianceRatio
  field_simp [(hs i).ne', (hs j).ne']
  ring

/-- Pairing off-diagonal entries of an orthogonal rotation with symmetric squared entries. -/
theorem trace_rotated_diagonal_pairs {s : Fin p → ℝ} (hs : ∀ i, 0 < s i)
    {U : Covariance p} (hU : U * Uᵀ = 1) (hsq : ∀ i j, U i j ^ 2 = U j i ^ 2) :
    ((diagonal s)⁻¹ * (U * diagonal s * Uᵀ)).trace - (p : ℝ) =
      ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), ((s i - s j) ^ 2 / (s i * s j)) * U i j ^ 2 := by
  rw [trace_rotated_diagonal hs hU,
    sum_pairs_lt Finset.univ (fun i j => (s j / s i - 1) * U i j ^ 2)
      (fun i => by simp [(hs i).ne'])]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact covarianceTerm_pair hs U (hsq i j)

/-- Rotate the `k`th basis vector towards `v`, using the sign convention of the paper. -/
noncomputable def planeRotation (k : Fin p) (v : Fin p → ℝ) (t : ℝ) : Covariance p :=
  let e : Fin p → ℝ := Pi.single k 1
  1 + Real.sin t • (vecMulVec v e - vecMulVec e v) +
    (Real.cos t - 1) • (vecMulVec e e + vecMulVec v v)

/-- The plane rotation is orthogonal when `v` is unit and perpendicular to `eₖ`. -/
theorem planeRotation_mul_transpose (k : Fin p) (v : Fin p → ℝ) (t : ℝ)
    (hvk : v k = 0) (hvv : v ⬝ᵥ v = 1) :
    planeRotation k v t * (planeRotation k v t)ᵀ = 1 := by
  let e : Fin p → ℝ := Pi.single k 1
  let J := vecMulVec v e - vecMulVec e v
  let P := vecMulVec e e + vecMulVec v v
  have hee : e ⬝ᵥ e = 1 := by simp [e]
  have hev : e ⬝ᵥ v = 0 := by simp [e, single_dotProduct, hvk]
  have hve : v ⬝ᵥ e = 0 := by simp [e, dotProduct_single, hvk]
  have hJT : Jᵀ = -J := by simp [J, transpose_sub, transpose_vecMulVec, neg_sub]
  have hPT : Pᵀ = P := by simp [P, transpose_add, transpose_vecMulVec]
  have hJJ : J * J = -P := by
    simp only [J, P, sub_mul, mul_sub, vecMulVec_mul_vecMulVec, hev, hve, hee, hvv,
      zero_smul, one_smul, vecMulVec_zero, sub_zero, zero_sub]
    abel
  have hPP : P * P = P := by
    simp [P, add_mul, mul_add, vecMulVec_mul_vecMulVec, hev, hve, hee, hvv]
  have hJP : J * P = J := by
    simp [J, P, sub_mul, mul_add, vecMulVec_mul_vecMulVec, hev, hve, hee, hvv]
    abel
  have hPJ : P * J = J := by
    simp [J, P, add_mul, mul_sub, vecMulVec_mul_vecMulVec, hev, hve, hee, hvv]
  change (1 + Real.sin t • J + (Real.cos t - 1) • P) *
    (1 + Real.sin t • J + (Real.cos t - 1) • P)ᵀ = 1
  simp only [transpose_add, transpose_smul, transpose_one, hJT, hPT, smul_neg]
  calc
    _ = (1 : Covariance p) +
        (2 * (Real.cos t - 1) + (Real.cos t - 1) ^ 2 + Real.sin t ^ 2) • P := by
      simp only [Matrix.add_mul, Matrix.mul_add, mul_neg, Matrix.mul_one, Matrix.one_mul,
        smul_mul_smul_comm, hJJ, hPP, hJP, hPJ, smul_neg]
      module
    _ = 1 := by
      rw [show 2 * (Real.cos t - 1) + (Real.cos t - 1) ^ 2 + Real.sin t ^ 2 = 0 by
        nlinarith [Real.sin_sq_add_cos_sq t], zero_smul, add_zero]

private theorem planeRotation_apply_ne (k : Fin p) (v : Fin p → ℝ) (t : ℝ)
    {i j : Fin p} (hij : i ≠ j) :
    let e : Fin p → ℝ := Pi.single k 1
    planeRotation k v t i j =
      Real.sin t * (v i * e j - e i * v j) + (Real.cos t - 1) * (e i * e j + v i * v j) := by
  simp [planeRotation, one_apply_ne hij, vecMulVec_apply, smul_eq_mul, mul_add]

private theorem planeRotation_head_sq (k : Fin p) (v : Fin p → ℝ) (t : ℝ)
    (hvk : v k = 0) {j : Fin p} (hj : j ≠ k) :
    planeRotation k v t k j ^ 2 = Real.sin t ^ 2 * v j ^ 2 ∧
      planeRotation k v t j k ^ 2 = Real.sin t ^ 2 * v j ^ 2 := by
  rw [planeRotation_apply_ne k v t hj.symm, planeRotation_apply_ne k v t hj]
  simp [Pi.single_eq_of_ne hj, hvk, mul_pow]

private theorem planeRotation_tail_sq (k : Fin p) (v : Fin p → ℝ) (t : ℝ)
    {i j : Fin p} (hi : i ≠ k) (hj : j ≠ k) (hij : i ≠ j) :
    planeRotation k v t i j ^ 2 = (1 - Real.cos t) ^ 2 * v i ^ 2 * v j ^ 2 := by
  rw [planeRotation_apply_ne k v t hij]
  simp only [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj, mul_zero, zero_mul, sub_self, zero_add]
  ring

/-- The exact head and tail contributions for the plane rotation in the lower bound. -/
theorem trace_planeRotation {s : Fin p → ℝ} (hs : ∀ i, 0 < s i)
    (k : Fin p) (v : Fin p → ℝ) (t : ℝ) (T : Finset (Fin p)) (hk : k ∉ T)
    (hv : ∀ i, i ∉ T → v i = 0) (hvv : v ⬝ᵥ v = 1) :
    ((diagonal s)⁻¹ * (planeRotation k v t * diagonal s * (planeRotation k v t)ᵀ)).trace - (p : ℝ) =
      Real.sin t ^ 2 * (∑ i ∈ T, ((s k - s i) ^ 2 / (s k * s i)) * v i ^ 2) +
        (1 - Real.cos t) ^ 2 *
          (∑ i ∈ T, ∑ j ∈ T.filter (i < ·), ((s i - s j) ^ 2 / (s i *
            s j)) * v i ^ 2 * v j ^ 2) := by
  let U := planeRotation k v t
  let f (i j : Fin p) := (s j / s i - 1) * U i j ^ 2
  have hvk := hv k hk
  have hself (i : Fin p) : f i i = 0 := by simp [f, (hs i).ne']
  have hne (i : Fin p) (hi : i ∈ T) : i ≠ k := fun h => hk (h ▸ hi)
  have hzero (i j : Fin p) (hi : i ∉ insert k T) : f i j = 0 ∧ f j i = 0 := by
    have hi' : i ≠ k ∧ i ∉ T := by simpa using hi
    rcases eq_or_ne i j with rfl | hij
    · exact ⟨hself i, hself i⟩
    · simp [f, U, planeRotation_apply_ne k v t hij, planeRotation_apply_ne k v t hij.symm,
        Pi.single_eq_of_ne hi'.1, hv i hi'.2]
  have hsupport : (∑ i, ∑ j, f i j) = ∑ i ∈ insert k T, ∑ j ∈ insert k T, f i j := by
    symm
    calc
      (∑ i ∈ insert k T, ∑ j ∈ insert k T, f i j) = ∑ i ∈ insert k T, ∑ j, f i j := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => (hzero j i hj).2)
      _ = ∑ i, ∑ j, f i j :=
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi =>
          Finset.sum_eq_zero (fun j _ => (hzero i j hi).1))
  have hsplit : (∑ i ∈ insert k T, ∑ j ∈ insert k T, f i j) =
      (∑ i ∈ T, (f k i + f i k)) + ∑ i ∈ T, ∑ j ∈ T, f i j := by
    rw [Finset.sum_insert hk]
    simp only [Finset.sum_insert hk, hself, zero_add, Finset.sum_add_distrib]
    abel
  have hhead (i : Fin p) (hi : i ∈ T) : f k i + f i k =
      Real.sin t ^ 2 * (covarianceRatio s k i * v i ^ 2) := by
    obtain ⟨ha, hb⟩ := planeRotation_head_sq k v t hvk (hne i hi)
    change (s i / s k - 1) * U k i ^ 2 + (s k / s i - 1) * U i k ^ 2 = _
    rw [covarianceTerm_pair hs U (ha.trans hb.symm), ha]
    ring
  have htail (i j : Fin p) (hi : i ∈ T) (hj : j ∈ T.filter (i < ·)) : f i j + f j i =
      (1 - Real.cos t) ^ 2 * (covarianceRatio s i j * v i ^ 2 * v j ^ 2) := by
    have hj' := Finset.mem_filter.mp hj
    have ha := planeRotation_tail_sq k v t (hne i hi) (hne j hj'.1) hj'.2.ne
    have hb := planeRotation_tail_sq k v t (hne j hj'.1) (hne i hi) hj'.2.ne.symm
    have hsq : U i j ^ 2 = U j i ^ 2 := by
      change planeRotation k v t i j ^ 2 = planeRotation k v t j i ^ 2
      rw [ha, hb]
      ring
    change (s j / s i - 1) * U i j ^ 2 + (s i / s j - 1) * U j i ^ 2 = _
    rw [covarianceTerm_pair hs U hsq, ha]
    ring
  rw [trace_rotated_diagonal hs (planeRotation_mul_transpose k v t hvk hvv)]
  change (∑ i, ∑ j, f i j) = _
  rw [hsupport, hsplit, sum_pairs_lt T f hself]
  simp only [Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl hhead
  · exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl (fun j hj => htail i j hi hj)

/-- The design KL for the plane rotation with diagonal reference covariance. -/
theorem klDiv_gaussianRows_planeRotation (n : ℕ) {s : Fin p → ℝ} (hs : ∀ i, 0 < s i)
    (k : Fin p) (v : Fin p → ℝ) (t : ℝ) (T : Finset (Fin p)) (hk : k ∉ T)
    (hv : ∀ i, i ∉ T → v i = 0) (hvv : v ⬝ᵥ v = 1) :
    klDiv (gaussianRows n (planeRotation k v t * diagonal s * (planeRotation k v t)ᵀ))
        (gaussianRows n (diagonal s)) =
      ENNReal.ofReal ((n : ℝ) / 2 *
        (Real.sin t ^ 2 * (∑ i ∈ T, ((s k - s i) ^ 2 / (s k * s i)) * v i ^ 2) +
          (1 - Real.cos t) ^ 2 *
            (∑ i ∈ T, ∑ j ∈ T.filter (i < ·), ((s i - s j) ^ 2 / (s i *
              s j)) * v i ^ 2 * v j ^ 2))) := by
  rw [klDiv_gaussianRows_rotation n (Matrix.posDef_diagonal_iff.mpr hs)
    (planeRotation_mul_transpose k v t (hv k hk) hvv), trace_planeRotation hs k v t T hk hv hvv]

/-- The design KL is at most `n / 2 * (s k / c) * t^2` for any angle when
the rotated tail is supported on coordinates with variance in `[c, 2*c]`. -/
theorem klDiv_gaussianRows_planeRotation_le (n : ℕ) {s : Fin p → ℝ} (hs : ∀ i, 0 < s i)
    (k : Fin p) (v : Fin p → ℝ) (t : ℝ) (T : Finset (Fin p)) (hk : k ∉ T)
    (hv : ∀ i, i ∉ T → v i = 0) (hvv : v ⬝ᵥ v = 1)
    {c : ℝ} (hc : 0 < c) (hkc : c ≤ s k) (hT : ∀ i ∈ T, c ≤ s i ∧ s i ≤ 2 * c) :
    klDiv (gaussianRows n (planeRotation k v t * diagonal s * (planeRotation k v t)ᵀ))
        (gaussianRows n (diagonal s)) ≤ ENNReal.ofReal ((n : ℝ) / 2 * (s k / c * t ^ 2)) := by
  have hsupport_norm : (∑ i ∈ T, v i ^ 2) = 1 := by
    calc
      _ = ∑ i : Fin p, v i ^ 2 :=
        Finset.sum_subset (Finset.subset_univ T) (fun i _ hi => by simp [hv i hi])
      _ = 1 := by simpa only [dotProduct, pow_two] using hvv
  have hhead (i : Fin p) (hi : i ∈ T) : covarianceRatio s k i ≤ s k / c := by
    obtain ⟨hlo, hhi⟩ := hT i hi
    unfold covarianceRatio
    calc
      _ ≤ s k ^ 2 / (s k * s i) := by
        apply div_le_div_of_nonneg_right _ (mul_nonneg (hs k).le (hs i).le)
        exact sq_le_sq' (by linarith) (by linarith [hs i])
      _ = s k / s i := by rw [pow_two, mul_div_mul_left _ _ (hs k).ne']
      _ ≤ s k / c := div_le_div_of_nonneg_left (hs k).le hc hlo
  have htail (i j : Fin p) (hi : i ∈ T) (hj : j ∈ T) : covarianceRatio s i j ≤ 1 := by
    obtain ⟨hilo, hihi⟩ := hT i hi
    obtain ⟨hjlo, hjhi⟩ := hT j hj
    unfold covarianceRatio
    apply (div_le_iff₀ (mul_pos (hs i) (hs j))).mpr
    rw [one_mul]
    calc
      (s i - s j) ^ 2 ≤ c ^ 2 := sq_le_sq' (by linarith) (by linarith)
      _ ≤ s i * s j := by
        rw [pow_two]
        exact mul_le_mul hilo hjlo hc.le (hs i).le
  have hhead_sum : (∑ i ∈ T, covarianceRatio s k i * v i ^ 2) ≤ s k / c := by
    calc
      _ ≤ ∑ i ∈ T, (s k / c) * v i ^ 2 :=
        Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hhead i hi) (sq_nonneg _))
      _ = _ := by rw [← Finset.mul_sum, hsupport_norm, mul_one]
  have htail_sum :
      (∑ i ∈ T, ∑ j ∈ T.filter (i < ·), covarianceRatio s i j * v i ^ 2 * v j ^ 2) ≤ 1 := by
    calc
      _ ≤ ∑ i ∈ T, ∑ j ∈ T, v i ^ 2 * v j ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        calc
          _ ≤ ∑ j ∈ T.filter (i < ·), v i ^ 2 * v j ^ 2 := by
            apply Finset.sum_le_sum
            intro j hj
            have h := htail i j hi (Finset.mem_filter.mp hj).1
            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
                (sq_nonneg (v i))) (sq_nonneg (v j))
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (by intros; positivity)
      _ = 1 := by
        simp_rw [← Finset.mul_sum, hsupport_norm, mul_one]
        exact hsupport_norm
  have hscale : 1 ≤ s k / c := (le_div_iff₀ hc).mpr (by simpa only [one_mul] using hkc)
  have hangle : Real.sin t ^ 2 + (1 - Real.cos t) ^ 2 ≤ t ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq t, Real.one_sub_sq_div_two_le_cos (x := t)]
  rw [klDiv_gaussianRows_planeRotation n hs k v t T hk hv hvv]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ Real.sin t ^ 2 * (s k / c) + (1 - Real.cos t) ^ 2 * (s k / c) :=
      add_le_add (mul_le_mul_of_nonneg_left hhead_sum (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (htail_sum.trans hscale) (sq_nonneg _))
    _ = s k / c * (Real.sin t ^ 2 + (1 - Real.cos t) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hangle (by positivity)

/-- At the testing angle the design KL is at most `ε₀ * T.card / 2`. -/
theorem klDiv_gaussianRows_planeRotation_testingAngle_le {n : ℕ} (hn : 0 < n)
    {s : Fin p → ℝ} (hs : ∀ i, 0 < s i)
    (k : Fin p) (v : Fin p → ℝ) (t : ℝ) (T : Finset (Fin p)) (hk : k ∉ T)
    (hv : ∀ i, i ∉ T → v i = 0) (hvv : v ⬝ᵥ v = 1)
    {c ε₀ : ℝ} (hc : 0 < c) (hkc : c ≤ s k) (hT : ∀ i ∈ T, c ≤ s i ∧ s i ≤ 2 * c)
    (hε : 0 ≤ ε₀) (ht : t ^ 2 = ε₀ * min 1 ((T.card : ℝ) / n) * (c / s k)) :
    klDiv (gaussianRows n (planeRotation k v t * diagonal s * (planeRotation k v t)ᵀ))
        (gaussianRows n (diagonal s)) ≤ ENNReal.ofReal (ε₀ * (T.card : ℝ) / 2) := by
  refine (klDiv_gaussianRows_planeRotation_le n hs k v t T hk hv hvv hc hkc hT).trans ?_
  apply ENNReal.ofReal_le_ofReal
  let α : ℝ := min 1 ((T.card : ℝ) / n)
  have hα : (n : ℝ) * α ≤ (T.card : ℝ) := by
    rw [mul_comm]
    exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp (min_le_right 1 _)
  rw [ht]
  change (n : ℝ) / 2 * (s k / c * (ε₀ * α * (c / s k))) ≤ _
  calc
    _ = (ε₀ / 2) * ((n : ℝ) * α) := by
      field_simp [hc.ne', (hs k).ne']
    _ ≤ (ε₀ / 2) * (T.card : ℝ) := mul_le_mul_of_nonneg_left hα (by positivity)
    _ = _ := by ring

end Papers.arxiv_2612_42617
