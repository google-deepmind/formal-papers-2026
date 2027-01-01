/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim, Hung V. Tran, Yuming P. Zhang
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim,
   Hung V. Tran, Yuming P. Zhang, "Newton's Method and Policy Iterations for Viscous
   Hamilton--Jacobi Equations", arXiv:2611.15678 (v2), https://arxiv.org/abs/2611.15678.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.Parabolic.Holder.Two
public import TauCeti.Analysis.PDE.Parabolic.Holder.Operator
public import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear
public import TauCeti.Analysis.PDE.Parabolic.Holder.Interpolation
public import TauCeti.Analysis.PDE.Parabolic.Holder.Trace
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import PaperLib.Analysis.ParabolicCauchyRegularity.SchauderEstimate
public import PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem.Forward

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Notation, Norms, and Linear Parabolic Operator Bridge

This file defines the base spaces, spatial gradients, Laplacian, Section 2.1 parabolic Hölder
norms, norm equivalence with `TauCeti.ParabolicC2HolderSpace`, parabolic Hölder composition
lemmas, and the sign bridge between `φ_t + b · Dφ - Δφ` and
`TauCeti.ParabolicC2HolderSpace.euclideanParabolicOperatorL`.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_15678

open Set Metric Topology TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open scoped NNReal ENNReal BoundedContinuousFunction InnerProductSpace

/-- Euclidean space `ℝⁿ` with the standard `ℓ²` inner product norm. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Closed parabolic space-time slab `ℝⁿ × [0, T]` equipped with the parabolic distance. -/
abbrev Slab (n : ℕ) (T : ℝ) : Type := slab (E := Euc n) 0 T

/-- Order-two parabolic Hölder space `X_T = C_b^{2+α, 1+α/2}(ℝⁿ × [0, T])`. -/
abbrev XT (n : ℕ) {T : ℝ} (hT : 0 < T) (α : ℝ≥0) : Type :=
  ParabolicC2HolderSpace α (Euc n) ℝ hT

/-- Spatial `C_b^{2,α}(ℝⁿ)` space for initial data `g`. -/
abbrev InitSpace (n : ℕ) (α : ℝ≥0) : Type := CkHolderSpace 2 α (Euc n) ℝ

/-- Initial time `0 ∈ [0, T]`. -/
def initTime {T : ℝ} (hT : 0 < T) : Icc (0 : ℝ) T := ⟨0, left_mem_Icc.2 hT.le⟩

theorem initTime_eq {T : ℝ} (hT : 0 < T) :
    initTime hT = ⟨0, left_mem_Icc.2 hT.le⟩ := by rw [initTime]

@[simp]
theorem initTime_val {T : ℝ} (hT : 0 < T) :
    ((initTime hT : Icc (0 : ℝ) T) : ℝ) = 0 := by
  rw [initTime_eq]

/-- Spatial coordinate of a point `p ∈ ℝⁿ × [0, T]`. -/
def slabSpace {n : ℕ} {T : ℝ} (p : Slab n T) : Euc n :=
  (p : ParabolicSpaceTime (Euc n)).space

/-- Real time coordinate of a point `p ∈ ℝⁿ × [0, T]`. -/
def slabTimeVal {n : ℕ} {T : ℝ} (p : Slab n T) : ℝ :=
  (slabTime p : ℝ)

@[simp]
theorem slabSpace_slabMk {n : ℕ} {T : ℝ} (x : Euc n) (t : Icc (0 : ℝ) T) :
    slabSpace (slabMk (E := Euc n) x t) = x := by
  simp [slabSpace]

@[simp]
theorem slabTimeVal_slabMk {n : ℕ} {T : ℝ} (x : Euc n) (t : Icc (0 : ℝ) T) :
    slabTimeVal (slabMk (E := Euc n) x t) = (t : ℝ) := by
  simp [slabTimeVal]

theorem slabTimeVal_eq {n : ℕ} {T : ℝ} (p : Slab n T) :
    slabTimeVal p = (slabTime p : ℝ) := by
  rw [slabTimeVal]

theorem continuous_slabSpace {n : ℕ} {T : ℝ} :
    Continuous (slabSpace (n := n) (T := T)) :=
  ParabolicSpaceTime.continuous_space.comp continuous_subtype_val

theorem continuous_slabTimeVal {n : ℕ} {T : ℝ} :
    Continuous (slabTimeVal (n := n) (T := T)) :=
  continuous_subtype_val.comp continuous_slabTime

theorem slabTimeVal_nonneg {n : ℕ} {T : ℝ} (p : Slab n T) : 0 ≤ slabTimeVal p := by
  rw [slabTimeVal_eq]; exact (slabTime p).2.1

theorem slabTimeVal_le {n : ℕ} {T : ℝ} (p : Slab n T) : slabTimeVal p ≤ T := by
  rw [slabTimeVal_eq]; exact (slabTime p).2.2

@[simp]
theorem slabMk_slabSpace_slabTime {n : ℕ} {T : ℝ} (p : Slab n T) :
    slabMk (slabSpace p) (slabTime p) = p := by
  simp [slabSpace]

theorem slab_nonempty {n : ℕ} {T : ℝ} (hT : 0 ≤ T) : Nonempty (Slab n T) :=
  ⟨slabMk 0 ⟨0, left_mem_Icc.2 hT⟩⟩

/-- Construct a `HolderWith` certificate from a real-valued norm bound. -/
theorem holderWith_of_norm_le {X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]
    {C r : ℝ≥0} {f : X → Y}
    (h : ∀ x y, ‖f x - f y‖ ≤ (C : ℝ) * dist x y ^ (r : ℝ)) : HolderWith C r f := by
  intro x y
  rw [edist_dist, edist_dist, dist_eq_norm]
  calc ENNReal.ofReal ‖f x - f y‖
      ≤ ENNReal.ofReal ((C : ℝ) * dist x y ^ (r : ℝ)) := ENNReal.ofReal_le_ofReal (h x y)
    _ = (C : ℝ≥0∞) * ENNReal.ofReal (dist x y) ^ (r : ℝ) := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg r)]

theorem dist_slabSpace_le {n : ℕ} {T : ℝ} (p q : Slab n T) :
    dist (slabSpace p) (slabSpace q) ≤ dist p q :=
  dist_space_le (p : ParabolicSpaceTime (Euc n)) (q : ParabolicSpaceTime (Euc n))

theorem sqrt_abs_slabTime_sub_le {n : ℕ} {T : ℝ} (p q : Slab n T) :
    √|slabTimeVal p - slabTimeVal q| ≤ dist p q := by
  simp only [slabTimeVal, coe_slabTime]
  exact sqrt_abs_time_sub_le_dist (p : ParabolicSpaceTime (Euc n)) (q : ParabolicSpaceTime (Euc n))

theorem abs_slabTime_sub_le_of_dist_le_one {n : ℕ} {T : ℝ} (p q : Slab n T)
    (hpq : dist p q ≤ 1) : |slabTimeVal p - slabTimeVal q| ≤ dist p q := by
  simp only [slabTimeVal, coe_slabTime]
  exact abs_time_sub_le_dist_of_dist_le_one
    (p : ParabolicSpaceTime (Euc n)) (q : ParabolicSpaceTime (Euc n)) hpq

/-! ### Euclidean Basis Expansion, Spatial Gradient, and Laplacian -/

theorem euc_eq_sum_single {n : ℕ} (ξ : Euc n) :
    ξ = ∑ i : Fin n, ξ i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- Linear isometry identifying `(Euc n →L[ℝ] ℝ)` with `Euc n`. -/
def covectorToEucL (n : ℕ) : (Euc n →L[ℝ] ℝ) →L[ℝ] Euc n :=
  ∑ i : Fin n,
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).smulRight
      (EuclideanSpace.single i (1 : ℝ))

@[simp]
theorem covectorToEucL_apply {n : ℕ} (φ : Euc n →L[ℝ] ℝ) (i : Fin n) :
    covectorToEucL n φ i = φ (EuclideanSpace.single i 1) := by
  simp [covectorToEucL, Finset.sum_apply, Pi.single_apply]

theorem inner_covectorToEucL {n : ℕ} (φ : Euc n →L[ℝ] ℝ) (ξ : Euc n) :
    ⟪covectorToEucL n φ, ξ⟫_ℝ = φ ξ := by
  have hrep : ξ = ∑ i : Fin n, ξ i • EuclideanSpace.single i (1 : ℝ) := euc_eq_sum_single ξ
  conv_rhs => rw [hrep, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [RCLike.inner_apply, conj_trivial, covectorToEucL_apply]

theorem norm_covectorToEucL {n : ℕ} (φ : Euc n →L[ℝ] ℝ) :
    ‖covectorToEucL n φ‖ = ‖φ‖ := by
  refine le_antisymm ?_ ?_
  · by_cases h0 : covectorToEucL n φ = 0
    · simp [h0]
    have hsq : ‖covectorToEucL n φ‖ ^ 2 ≤ ‖φ‖ * ‖covectorToEucL n φ‖ := by
      calc ‖covectorToEucL n φ‖ ^ 2
          = ⟪covectorToEucL n φ, covectorToEucL n φ⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = φ (covectorToEucL n φ) := inner_covectorToEucL φ _
        _ ≤ ‖φ‖ * ‖covectorToEucL n φ‖ := (le_abs_self _).trans (φ.le_opNorm _)
    exact le_of_mul_le_mul_right (by simpa [sq] using hsq) (norm_pos_iff.mpr h0)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ ?_
    rw [← inner_covectorToEucL φ ξ, Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _

/-- The spatial gradient vector `Du(x, t) ∈ ℝⁿ` of `u ∈ X_T` at `(x, t) ∈ ℝⁿ × [0, T]`. -/
def gradVec {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : XT n hT α) (p : Slab n T) : Euc n :=
  covectorToEucL n (spatialFDerivL u p)

theorem gradVec_def {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : XT n hT α) (p : Slab n T) :
    gradVec u p = covectorToEucL n (spatialFDerivL u p) := by
  rw [gradVec]

@[simp]
theorem gradVec_apply {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : XT n hT α) (p : Slab n T) (i : Fin n) :
    gradVec u p i = spatialFDerivL u p (EuclideanSpace.single i 1) :=
  covectorToEucL_apply _ i

@[simp]
theorem inner_gradVec_eq_spatialFDerivL {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : XT n hT α) (p : Slab n T) (ξ : Euc n) :
    ⟪gradVec u p, ξ⟫_ℝ = spatialFDerivL u p ξ :=
  inner_covectorToEucL _ ξ

@[simp]
theorem norm_gradVec_eq {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : XT n hT α) (p : Slab n T) :
    ‖gradVec u p‖ = ‖spatialFDerivL u p‖ :=
  norm_covectorToEucL _

theorem norm_gradVec_sub_eq {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : XT n hT α) (p q : Slab n T) :
    ‖gradVec u p - gradVec u q‖ = ‖spatialFDerivL u p - spatialFDerivL u q‖ := by
  simpa [gradVec, ← map_sub] using norm_covectorToEucL (spatialFDerivL u p - spatialFDerivL u q)

@[simp]
theorem gradVec_zero {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (p : Slab n T) :
    gradVec (0 : XT n hT α) p = 0 := by
  simp [gradVec]

@[simp]
theorem gradVec_add {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u v : XT n hT α) (p : Slab n T) :
    gradVec (u + v) p = gradVec u p + gradVec v p := by
  simp [gradVec]

@[simp]
theorem gradVec_sub {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u v : XT n hT α) (p : Slab n T) :
    gradVec (u - v) p = gradVec u p - gradVec v p := by
  simp [gradVec]

@[simp]
theorem gradVec_neg {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : XT n hT α) (p : Slab n T) :
    gradVec (-u) p = -gradVec u p := by
  simp [gradVec]

@[simp]
theorem gradVec_smul {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (c : ℝ) (u : XT n hT α) (p : Slab n T) :
    gradVec (c • u) p = c • gradVec u p := by
  simp [gradVec]

/-- Parabolic Hölder gradient field `Du` valued in `Euc n`. -/
def gradVecHolderL {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα : α ≤ 1) :
    XT n hT α →L[ℝ] HolderSpace α (Slab n T) (Euc n) :=
  (HolderSpace.compLeftL (α := α) (X := Slab n T) (covectorToEucL n)).comp
    (spatialFDerivHolderL hα)

@[simp]
theorem gradVecHolderL_apply {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα : α ≤ 1)
    (u : XT n hT α) (p : Slab n T) :
    gradVecHolderL hα u p = gradVec u p := by
  simp [gradVecHolderL, gradVec, HolderSpace.compLeftL_apply, spatialFDerivHolderL_apply]

/-- The spatial Laplacian `Δu(x, t) = ∑ᵢ ∂ᵢ² u(x, t)` of `u ∈ X_T`. -/
def laplVal {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : XT n hT α) (p : Slab n T) : ℝ :=
  ∑ i : Fin n, spatialSecondFDerivL u p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)

@[simp]
theorem laplVal_zero {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (p : Slab n T) :
    laplVal (0 : XT n hT α) p = 0 := by
  simp [laplVal]

@[simp]
theorem laplVal_add {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u v : XT n hT α) (p : Slab n T) :
    laplVal (u + v) p = laplVal u p + laplVal v p := by
  simp [laplVal, Finset.sum_add_distrib]

@[simp]
theorem laplVal_sub {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u v : XT n hT α) (p : Slab n T) :
    laplVal (u - v) p = laplVal u p - laplVal v p := by
  simp [laplVal, Finset.sum_sub_distrib]

@[simp]
theorem laplVal_neg {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : XT n hT α) (p : Slab n T) :
    laplVal (-u) p = -laplVal u p := by
  simp [laplVal, Finset.sum_neg_distrib]

@[simp]
theorem laplVal_smul {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (c : ℝ) (u : XT n hT α) (p : Slab n T) :
    laplVal (c • u) p = c * laplVal u p := by
  simp [laplVal, Finset.mul_sum]

theorem laplVal_def {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : XT n hT α) (p : Slab n T) :
    laplVal u p =
      ∑ i : Fin n, spatialSecondFDerivL u p (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) := by
  rw [laplVal]

@[simp]
theorem laplVal_const {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (c : ℝ) (p : Slab n T) :
    laplVal (ParabolicC2HolderSpace.const (α := α) (E := Euc n) (hab := hT) c) p = 0 := by
  simp [laplVal]

/-- `laplVal u p` agrees with TauCeti's slice Laplacian `Δ (y ↦ u(y, t)) x`. -/
theorem laplVal_eq_laplacian {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα : α ≤ 1)
    (u : XT n hT α) (p : Slab n T) :
    laplVal u p = Laplacian.laplacian (fun y ↦ u (slabMk y (slabTime p))) (slabSpace p) := by
  have h1 := euclideanParabolicOperatorL_one_apply (ι := Fin n) hα u p
  have h2 := euclideanParabolicOperatorL_apply (ht := hT) hα
    (a := fun i j ↦ HolderSpace.const ((1 : Matrix (Fin n) (Fin n) ℝ) i j))
    (b := 0) (c := 0) u p
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n,
        (1 : Matrix (Fin n) (Fin n) ℝ) i j *
          spatialSecondFDerivL u p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      laplVal u p := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.one_apply]
  rw [h2] at h1
  simp only [HolderSpace.const_apply, Pi.zero_apply, HolderSpace.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, hsum] at h1
  have hspace : (p : ParabolicSpaceTime (Euc n)).space = slabSpace p := rfl
  rw [hspace] at h1
  exact sub_right_inj.mp h1

/-! ### Section 2.1 Parabolic Hölder Norms and Equivalence -/

/-- Matrix Frobenius representation `(Euc n →L[ℝ] Euc n →L[ℝ] ℝ) →L[ℝ] Euc (n × n)` for
`paperXTNorm`. -/
def bilinToFrob (n : ℕ) (A : Euc n →L[ℝ] Euc n →L[ℝ] ℝ) : EuclideanSpace ℝ (Fin n × Fin n) :=
  WithLp.toLp 2 fun ij ↦ A (EuclideanSpace.single ij.1 1) (EuclideanSpace.single ij.2 1)

theorem norm_bilinToFrob_le {n : ℕ} (A : Euc n →L[ℝ] Euc n →L[ℝ] ℝ) :
    ‖bilinToFrob n A‖ ≤ (n : ℝ) * ‖A‖ := by
  have hsq : ‖bilinToFrob n A‖ ^ 2 ≤ ((n : ℝ) * ‖A‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ ij : Fin n × Fin n, ‖bilinToFrob n A ij‖ ^ 2
        ≤ ∑ _ij : Fin n × Fin n, ‖A‖ ^ 2 := by
          refine Finset.sum_le_sum fun ij _ ↦ ?_
          have h1 : ‖EuclideanSpace.single ij.1 (1 : ℝ)‖ ≤ 1 := by
            simp [PiLp.norm_single]
          have h2 : ‖EuclideanSpace.single ij.2 (1 : ℝ)‖ ≤ 1 := by
            simp [PiLp.norm_single]
          have hA : |A (EuclideanSpace.single ij.1 1) (EuclideanSpace.single ij.2 1)| ≤ ‖A‖ := by
            calc |A (EuclideanSpace.single ij.1 1) (EuclideanSpace.single ij.2 1)|
                = ‖A (EuclideanSpace.single ij.1 1) (EuclideanSpace.single ij.2 1)‖ :=
                  (Real.norm_eq_abs _).symm
              _ ≤ ‖A‖ * ‖EuclideanSpace.single ij.1 (1 : ℝ)‖ *
                  ‖EuclideanSpace.single ij.2 (1 : ℝ)‖ := A.le_opNorm₂ _ _
              _ ≤ ‖A‖ * 1 * 1 := by gcongr
              _ = ‖A‖ := by ring
          rw [sq_le_sq, abs_of_nonneg (norm_nonneg A)]
          simpa [bilinToFrob, Real.norm_eq_abs] using hA
      _ = ((n : ℝ) * ‖A‖) ^ 2 := by
          simp [Finset.card_univ, Fintype.card_prod]
          ring
  exact le_of_sq_le_sq hsq (mul_nonneg (Nat.cast_nonneg n) (norm_nonneg A))

theorem norm_le_norm_bilinToFrob {n : ℕ} (A : Euc n →L[ℝ] Euc n →L[ℝ] ℝ) :
    ‖A‖ ≤ ‖bilinToFrob n A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun η ↦ ?_
  let t : EuclideanSpace ℝ (Fin n × Fin n) := WithLp.toLp 2 fun ij ↦ ξ ij.1 * η ij.2
  have hA : A ξ η = ⟪bilinToFrob n A, t⟫_ℝ := by
    have hξ : ξ = ∑ i : Fin n, ξ i • EuclideanSpace.single i (1 : ℝ) := euc_eq_sum_single ξ
    have hη : η = ∑ j : Fin n, η j • EuclideanSpace.single j (1 : ℝ) := euc_eq_sum_single η
    conv_lhs => rw [hξ, map_sum]
    simp only [map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    let f : Fin n × Fin n → ℝ := fun ij ↦
      (ξ ij.1 * η ij.2) * A (EuclideanSpace.single ij.1 1) (EuclideanSpace.single ij.2 1)
    calc ∑ i : Fin n, ξ i * (A (EuclideanSpace.single i 1) η)
        = ∑ i : Fin n, ξ i * ∑ j : Fin n, η j *
            A (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          conv_lhs => rw [hη, map_sum]
          simp [map_smul, smul_eq_mul]
      _ = ∑ i : Fin n, ∑ j : Fin n, f (i, j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by dsimp [f]; ring
      _ = ∑ ij : Fin n × Fin n, f ij := (Fintype.sum_prod_type f).symm
      _ = ⟪bilinToFrob n A, t⟫_ℝ := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun ij _ ↦ ?_
          simp [bilinToFrob, t, f, RCLike.inner_apply, conj_trivial]
  have ht : ‖t‖ = ‖ξ‖ * ‖η‖ := by
    have hsq : ‖t‖ ^ 2 = (‖ξ‖ * ‖η‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      calc ∑ ij : Fin n × Fin n, ‖t ij‖ ^ 2
          = ∑ i : Fin n, ∑ j : Fin n, ‖ξ i‖ ^ 2 * ‖η j‖ ^ 2 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            simp [t, Real.norm_eq_abs, mul_pow]
        _ = (∑ i : Fin n, ‖ξ i‖ ^ 2) * (∑ j : Fin n, ‖η j‖ ^ 2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
    exact sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mp hsq
  calc ‖A ξ η‖ = |⟪bilinToFrob n A, t⟫_ℝ| := by rw [hA, Real.norm_eq_abs]
    _ ≤ ‖bilinToFrob n A‖ * ‖t‖ := abs_real_inner_le_norm _ _
    _ = ‖bilinToFrob n A‖ * ‖ξ‖ * ‖η‖ := by rw [ht]; ring

/-- Supremum norm over the slab `ℝⁿ × [0, T]`. -/
def slabSupNorm {n : ℕ} {T : ℝ} {G : Type*} [NormedAddCommGroup G] (v : Slab n T → G) : ℝ :=
  sSup (Set.range fun p ↦ ‖v p‖)

theorem slabSupNorm_nonneg {n : ℕ} {T : ℝ} {G : Type*} [NormedAddCommGroup G]
    (v : Slab n T → G) : 0 ≤ slabSupNorm v := by
  by_cases hne : (Set.range fun p ↦ ‖v p‖).Nonempty
  · by_cases hbdd : BddAbove (Set.range fun p ↦ ‖v p‖)
    · rcases hne with ⟨y, p, rfl⟩
      exact (norm_nonneg (v p)).trans (le_csSup hbdd ⟨p, rfl⟩)
    · simp [slabSupNorm, Real.sSup_of_not_bddAbove hbdd]
  · simp [slabSupNorm, Set.not_nonempty_iff_eq_empty.mp hne]

theorem le_slabSupNorm {n : ℕ} {T : ℝ} {G : Type*} [NormedAddCommGroup G]
    {v : Slab n T → G} {M : ℝ} (hM : ∀ p, ‖v p‖ ≤ M) (p : Slab n T) :
    ‖v p‖ ≤ slabSupNorm v :=
  le_csSup ⟨M, by rintro _ ⟨q, rfl⟩; exact hM q⟩ ⟨p, rfl⟩

theorem slabSupNorm_le {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {G : Type*} [NormedAddCommGroup G]
    {v : Slab n T → G} {M : ℝ} (hM : ∀ p, ‖v p‖ ≤ M) :
    slabSupNorm v ≤ M := by
  have : Nonempty (Slab n T) := slab_nonempty hT
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨p, rfl⟩; exact hM p)

/-- Spatial supremum norm `|u|_0` on `X_T`. -/
def spatialSupNorm {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (u : XT n hT α) : ℝ :=
  slabSupNorm fun p ↦ u p

/-- Gradient supremum norm `|Du|_0` on `X_T`. -/
def gradSupNorm {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (u : XT n hT α) : ℝ :=
  slabSupNorm fun p ↦ gradVec u p

theorem spatialSupNorm_eq {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (u : XT n hT α) :
    spatialSupNorm u = ‖valueL u‖ := by
  refine le_antisymm ?_ ?_
  · exact slabSupNorm_le hT.le fun p ↦ (valueL u).norm_coe_le_norm p
  · exact (BoundedContinuousFunction.norm_le (slabSupNorm_nonneg _)).mpr fun p ↦
      le_slabSupNorm (fun q ↦ (valueL u).norm_coe_le_norm q) p

theorem gradSupNorm_eq {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (u : XT n hT α) :
    gradSupNorm u = ‖spatialFDerivL u‖ := by
  refine le_antisymm ?_ ?_
  · refine slabSupNorm_le hT.le fun p ↦ ?_
    rw [norm_gradVec_eq]
    exact (spatialFDerivL u).norm_coe_le_norm p
  · refine (BoundedContinuousFunction.norm_le (slabSupNorm_nonneg _)).mpr fun p ↦ ?_
    change ‖spatialFDerivL u p‖ ≤ gradSupNorm u
    rw [← norm_gradVec_eq]
    exact le_slabSupNorm
      (fun q ↦ by rw [norm_gradVec_eq]; exact (spatialFDerivL u).norm_coe_le_norm q)
      p

theorem spatialSupNorm_le {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    {u : XT n hT α} {M : ℝ} (hM : ∀ p : Slab n T, ‖u p‖ ≤ M) :
    spatialSupNorm u ≤ M := by
  rw [spatialSupNorm]
  exact slabSupNorm_le hT.le hM

theorem gradSupNorm_nonneg {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : XT n hT α) : 0 ≤ gradSupNorm u := by
  rw [gradSupNorm]
  exact slabSupNorm_nonneg _

theorem le_gradSupNorm {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : XT n hT α) (p : Slab n T) :
    ‖gradVec u p‖ ≤ gradSupNorm u := by
  rw [gradSupNorm]
  exact le_slabSupNorm (fun q ↦ by
    rw [norm_gradVec_eq]; exact (spatialFDerivL u).norm_coe_le_norm q) p

/-- Spatial unit-step Hölder seminorm `[w]_σ` from Section 2.1 (`GGKTZ_revised.tex:492`). -/
def unitSpaceSemiNorm {n : ℕ} {T : ℝ} {G : Type*} [NormedAddCommGroup G]
    (σ : ℝ≥0) (v : Slab n T → G) : ℝ :=
  sSup (insert 0 { q : ℝ | ∃ (x y : Euc n) (t : Icc (0 : ℝ) T),
    x ≠ y ∧ ‖x - y‖ ≤ 1 ∧ q = ‖v (slabMk x t) - v (slabMk y t)‖ / ‖x - y‖ ^ (σ : ℝ) })

/-- Temporal unit-step Hölder seminorm `[w]_{t;γ}` from Section 2.1 (`GGKTZ_revised.tex:503`). -/
def unitTimeSemiNorm {n : ℕ} {T : ℝ} {G : Type*} [NormedAddCommGroup G]
    (γ : ℝ≥0) (v : Slab n T → G) : ℝ :=
  sSup (insert 0 { q : ℝ | ∃ (x : Euc n) (t τ : Icc (0 : ℝ) T),
    t ≠ τ ∧ |(t : ℝ) - τ| ≤ 1 ∧
      q = ‖v (slabMk x t) - v (slabMk x τ)‖ / |(t : ℝ) - τ| ^ (γ : ℝ) })

/-- Parabolic norm `|w|_{α,α/2} = |w|_0 + [w]_α + [w]_{t;α/2}` (`GGKTZ_revised.tex:512`). -/
def paperParabolicNorm {n : ℕ} {T : ℝ} {G : Type*} [NormedAddCommGroup G]
    (α : ℝ≥0) (v : Slab n T → G) : ℝ :=
  slabSupNorm v + unitSpaceSemiNorm α v + unitTimeSemiNorm (α / 2) v

/-- Standard parabolic `C_b^{2+α,1+α/2}` norm from Section 2.1 (`GGKTZ_revised.tex:521`). -/
def paperXTNorm {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (u : XT n hT α) : ℝ :=
  spatialSupNorm u + gradSupNorm u + paperParabolicNorm α (fun p ↦ bilinToFrob n
    (spatialSecondFDerivL u p)) + paperParabolicNorm α (fun p ↦ timeDerivL u p) +
      unitTimeSemiNorm ((1 + α) / 2) (fun p ↦ gradVec u p)

theorem unitSpaceSemiNorm_nonneg {n : ℕ} {T : ℝ} {G : Type*} [NormedAddCommGroup G]
    (σ : ℝ≥0) (v : Slab n T → G) : 0 ≤ unitSpaceSemiNorm σ v := by
  by_cases hbdd : BddAbove (insert 0 { q : ℝ | ∃ (x y : Euc n) (t : Icc (0 : ℝ) T),
      x ≠ y ∧ ‖x - y‖ ≤ 1 ∧ q = ‖v (slabMk x t) - v (slabMk y t)‖ / ‖x - y‖ ^ (σ : ℝ) })
  · exact le_csSup hbdd (mem_insert 0 _)
  · rw [unitSpaceSemiNorm, Real.sSup_of_not_bddAbove hbdd]

theorem unitTimeSemiNorm_nonneg {n : ℕ} {T : ℝ} {G : Type*} [NormedAddCommGroup G]
    (γ : ℝ≥0) (v : Slab n T → G) : 0 ≤ unitTimeSemiNorm γ v := by
  by_cases hbdd : BddAbove (insert 0 { q : ℝ | ∃ (x : Euc n) (t τ : Icc (0 : ℝ) T),
      t ≠ τ ∧ |(t : ℝ) - τ| ≤ 1 ∧
        q = ‖v (slabMk x t) - v (slabMk x τ)‖ / |(t : ℝ) - τ| ^ (γ : ℝ) })
  · exact le_csSup hbdd (mem_insert 0 _)
  · rw [unitTimeSemiNorm, Real.sSup_of_not_bddAbove hbdd]

private theorem dist_slabMk_same_time {n : ℕ} {T : ℝ} (x y : Euc n) (t : Icc (0 : ℝ) T) :
    dist (slabMk (E := Euc n) x t) (slabMk y t) = ‖x - y‖ := by
  rw [Subtype.dist_eq, dist_eq, space_slabMk, space_slabMk, time_slabMk, time_slabMk]
  simp [dist_eq_norm]

private theorem dist_slabMk_same_space {n : ℕ} {T : ℝ} (x : Euc n) (t τ : Icc (0 : ℝ) T) :
    dist (slabMk (E := Euc n) x t) (slabMk x τ) = √|(t : ℝ) - τ| := by
  rw [Subtype.dist_eq, dist_eq, space_slabMk, space_slabMk, time_slabMk, time_slabMk]
  simp

private theorem unitSpaceSemiNorm_le_of_holderWith {n : ℕ} {T : ℝ} {G : Type*}
    [NormedAddCommGroup G] {α : ℝ≥0} {v : Slab n T → G} {K : ℝ≥0}
    (hv : HolderWith K α v) : unitSpaceSemiNorm α v ≤ K := by
  refine csSup_le (insert_nonempty 0 _) ?_
  rintro q (rfl | ⟨x, y, t, hxy, _, rfl⟩)
  · exact NNReal.coe_nonneg K
  · have hdist := dist_slabMk_same_time x y t
    have hpos : 0 < ‖x - y‖ ^ (α : ℝ) := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) _
    rw [div_le_iff₀ hpos]
    simpa only [hdist, dist_eq_norm] using hv.dist_le (slabMk x t) (slabMk y t)

private theorem unitTimeSemiNorm_le_of_holderWith {n : ℕ} {T : ℝ} {G : Type*}
    [NormedAddCommGroup G] {α : ℝ≥0} {v : Slab n T → G} {K : ℝ≥0}
    (hv : HolderWith K α v) : unitTimeSemiNorm (α / 2) v ≤ K := by
  refine csSup_le (insert_nonempty 0 _) ?_
  rintro q (rfl | ⟨x, t, τ, htτ, _, rfl⟩)
  · exact NNReal.coe_nonneg K
  · have hdist := dist_slabMk_same_space x t τ
    have hpow : dist (slabMk (E := Euc n) x t) (slabMk x τ) ^ (α : ℝ) =
        |(t : ℝ) - τ| ^ ((α / 2 : ℝ≥0) : ℝ) := by
      rw [hdist, Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _)]
      congr 1
      push_cast
      ring
    have hne : (t : ℝ) - τ ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr htτ)
    have hpos : 0 < |(t : ℝ) - τ| ^ ((α / 2 : ℝ≥0) : ℝ) :=
      Real.rpow_pos_of_pos (abs_pos.mpr hne) _
    rw [div_le_iff₀ hpos]
    have hbound := hv.dist_le (slabMk x t) (slabMk x τ)
    rw [hpow] at hbound
    simpa only [dist_eq_norm] using hbound

private theorem nnHolderNorm_le_paperParabolicNorm {n : ℕ} {T : ℝ} (_hT : 0 ≤ T) {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ≥0} (f : HolderSpace α (Slab n T) G) :
    (nnHolderNorm α (f : Slab n T → G) : ℝ) ≤
      4 * slabSupNorm (fun p ↦ f p) + unitSpaceSemiNorm α (fun p ↦ f p) +
        unitTimeSemiNorm (α / 2) (fun p ↦ f p) := by
  have hM : 0 ≤ slabSupNorm (fun p ↦ f p) := slabSupNorm_nonneg _
  have hS : 0 ≤ unitSpaceSemiNorm α (fun p ↦ f p) := unitSpaceSemiNorm_nonneg _ _
  have hT_nonneg : 0 ≤ unitTimeSemiNorm (α / 2) (fun p ↦ f p) := unitTimeSemiNorm_nonneg _ _
  have hS_bdd : BddAbove (insert 0 { q : ℝ | ∃ (x y : Euc n) (t : Icc (0 : ℝ) T),
      x ≠ y ∧ ‖x - y‖ ≤ 1 ∧
        q = ‖f (slabMk x t) - f (slabMk y t)‖ / ‖x - y‖ ^ (α : ℝ) }) := by
    refine ⟨(nnHolderNorm α (f : Slab n T → G) : ℝ), ?_⟩
    rintro q (rfl | ⟨x, y, t, hxy, _, rfl⟩)
    · exact NNReal.coe_nonneg _
    · have hpos : 0 < ‖x - y‖ ^ (α : ℝ) := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) _
      rw [div_le_iff₀ hpos]
      have hdist := dist_slabMk_same_time x y t
      simpa only [hdist, dist_eq_norm] using f.holderWith.dist_le (slabMk x t) (slabMk y t)
  have hT_bdd : BddAbove (insert 0 { q : ℝ | ∃ (x : Euc n) (t τ : Icc (0 : ℝ) T),
      t ≠ τ ∧ |(t : ℝ) - τ| ≤ 1 ∧
        q = ‖f (slabMk x t) - f (slabMk x τ)‖ / |(t : ℝ) - τ| ^ ((α / 2 : ℝ≥0) : ℝ) }) := by
    refine ⟨(nnHolderNorm α (f : Slab n T → G) : ℝ), ?_⟩
    rintro q (rfl | ⟨x, t, τ, htτ, _, rfl⟩)
    · exact NNReal.coe_nonneg _
    · have hne : (t : ℝ) - τ ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr htτ)
      have hpos : 0 < |(t : ℝ) - τ| ^ ((α / 2 : ℝ≥0) : ℝ) :=
        Real.rpow_pos_of_pos (abs_pos.mpr hne) _
      rw [div_le_iff₀ hpos]
      have hdist := dist_slabMk_same_space x t τ
      have hpow : dist (slabMk (E := Euc n) x t) (slabMk x τ) ^ (α : ℝ) =
          |(t : ℝ) - τ| ^ ((α / 2 : ℝ≥0) : ℝ) := by
        rw [hdist, Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _)]
        congr 1; push_cast; ring
      simpa only [hpow, dist_eq_norm] using f.holderWith.dist_le (slabMk x t) (slabMk x τ)
  let K : ℝ≥0 := ⟨4 * slabSupNorm (fun p ↦ f p) + unitSpaceSemiNorm α (fun p ↦ f p) +
    unitTimeSemiNorm (α / 2) (fun p ↦ f p), by linarith⟩
  change (nnHolderNorm α (f : Slab n T → G) : ℝ) ≤ (K : ℝ)
  exact_mod_cast HolderWith.nnholderNorm_le <| holderWith_of_norm_le fun p q ↦ by
    let x := slabSpace p; let t := slabTime p
    let y := slabSpace q; let τ := slabTime q
    have hsup : ∀ r : Slab n T, ‖f r‖ ≤ slabSupNorm fun s ↦ f s :=
      le_slabSupNorm fun s ↦ by
        simpa only [HolderSpace.toBoundedContinuousFunction_apply] using
          f.toBoundedContinuousFunction.norm_coe_le_norm s
    have hsp : ‖f (slabMk x t) - f (slabMk y t)‖ ≤
        (2 * slabSupNorm (fun s ↦ f s) + unitSpaceSemiNorm α (fun s ↦ f s)) *
          dist p q ^ (α : ℝ) := by
      by_cases hxy : x = y
      · simp only [hxy, sub_self, norm_zero]
        exact mul_nonneg (by linarith) (Real.rpow_nonneg dist_nonneg _)
      · by_cases hle : ‖x - y‖ ≤ 1
        · have hmem : ‖f (slabMk x t) - f (slabMk y t)‖ / ‖x - y‖ ^ (α : ℝ) ≤
              unitSpaceSemiNorm α fun s ↦ f s :=
            le_csSup hS_bdd (Or.inr ⟨x, y, t, hxy, hle, rfl⟩)
          have hpos : 0 < ‖x - y‖ ^ (α : ℝ) := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) _
          have h1 : ‖f (slabMk x t) - f (slabMk y t)‖ ≤
              unitSpaceSemiNorm α (fun s ↦ f s) * ‖x - y‖ ^ (α : ℝ) :=
            (div_le_iff₀ hpos).mp hmem
          have h2 : ‖x - y‖ ^ (α : ℝ) ≤ dist p q ^ (α : ℝ) := by
            refine Real.rpow_le_rpow (norm_nonneg _) ?_ α.2
            simpa [dist_eq_norm, x, y, slabSpace] using dist_slabSpace_le p q
          calc ‖f (slabMk x t) - f (slabMk y t)‖
              ≤ unitSpaceSemiNorm α (fun s ↦ f s) * ‖x - y‖ ^ (α : ℝ) := h1
            _ ≤ unitSpaceSemiNorm α (fun s ↦ f s) * dist p q ^ (α : ℝ) := by gcongr
            _ ≤ (2 * slabSupNorm (fun s ↦ f s) + unitSpaceSemiNorm α (fun s ↦ f s)) *
                dist p q ^ (α : ℝ) := by
              gcongr
              linarith
        · have hgt : (1 : ℝ) ≤ dist p q := by
            have h1 : (1 : ℝ) < ‖x - y‖ := not_le.mp hle
            have h2 : ‖x - y‖ ≤ dist p q := by
              simpa [dist_eq_norm, x, y, slabSpace] using dist_slabSpace_le p q
            linarith
          have hrpow : (1 : ℝ) ≤ dist p q ^ (α : ℝ) := Real.one_le_rpow hgt α.2
          calc ‖f (slabMk x t) - f (slabMk y t)‖
              ≤ ‖f (slabMk x t)‖ + ‖f (slabMk y t)‖ := norm_sub_le _ _
            _ ≤ slabSupNorm (fun s ↦ f s) + slabSupNorm (fun s ↦ f s) :=
                add_le_add (hsup _) (hsup _)
            _ = (2 * slabSupNorm fun s ↦ f s) * 1 := by ring
            _ ≤ (2 * slabSupNorm fun s ↦ f s) * dist p q ^ (α : ℝ) := by gcongr
            _ ≤ (2 * slabSupNorm (fun s ↦ f s) + unitSpaceSemiNorm α (fun s ↦ f s)) *
                dist p q ^ (α : ℝ) := by
              gcongr
              linarith
    have htm : ‖f (slabMk y t) - f (slabMk y τ)‖ ≤
        (2 * slabSupNorm (fun s ↦ f s) + unitTimeSemiNorm (α / 2) (fun s ↦ f s)) *
          dist p q ^ (α : ℝ) := by
      by_cases htτ : t = τ
      · simp only [htτ, sub_self, norm_zero]
        exact mul_nonneg (by linarith) (Real.rpow_nonneg dist_nonneg _)
      · by_cases hle : |(t : ℝ) - τ| ≤ 1
        · have hne : (t : ℝ) - τ ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr htτ)
          have hpos : 0 < |(t : ℝ) - τ| ^ ((α / 2 : ℝ≥0) : ℝ) :=
            Real.rpow_pos_of_pos (abs_pos.mpr hne) _
          have hmem : ‖f (slabMk y t) - f (slabMk y τ)‖ /
              |(t : ℝ) - τ| ^ ((α / 2 : ℝ≥0) : ℝ) ≤
                unitTimeSemiNorm (α / 2) fun s ↦ f s :=
            le_csSup hT_bdd (Or.inr ⟨y, t, τ, htτ, hle, rfl⟩)
          have h1 : ‖f (slabMk y t) - f (slabMk y τ)‖ ≤
              unitTimeSemiNorm (α / 2) (fun s ↦ f s) *
                |(t : ℝ) - τ| ^ ((α / 2 : ℝ≥0) : ℝ) :=
            (div_le_iff₀ hpos).mp hmem
          have hpow : |(t : ℝ) - τ| ^ ((α / 2 : ℝ≥0) : ℝ) =
              (√|(t : ℝ) - τ|) ^ (α : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _)]
            congr 1; push_cast; ring
          have h2 : (√|(t : ℝ) - τ|) ^ (α : ℝ) ≤ dist p q ^ (α : ℝ) := by
            refine Real.rpow_le_rpow (Real.sqrt_nonneg _) ?_ α.2
            simpa [t, τ, slabTimeVal] using sqrt_abs_slabTime_sub_le p q
          rw [hpow] at h1
          calc ‖f (slabMk y t) - f (slabMk y τ)‖
              ≤ unitTimeSemiNorm (α / 2) (fun s ↦ f s) *
                  (√|(t : ℝ) - τ|) ^ (α : ℝ) := h1
            _ ≤ unitTimeSemiNorm (α / 2) (fun s ↦ f s) * dist p q ^ (α : ℝ) := by gcongr
            _ ≤ (2 * slabSupNorm (fun s ↦ f s) + unitTimeSemiNorm (α / 2) (fun s ↦ f s)) *
                dist p q ^ (α : ℝ) := by
              gcongr
              linarith
        · have hgt : (1 : ℝ) ≤ dist p q := by
            have h1 : (1 : ℝ) < |(t : ℝ) - τ| := not_le.mp hle
            have hsqrt : (1 : ℝ) ≤ √|(t : ℝ) - τ| := by
              rw [← Real.sqrt_one]
              exact Real.sqrt_le_sqrt h1.le
            have h2 : √|(t : ℝ) - τ| ≤ dist p q := by
              simpa [t, τ, slabTimeVal] using sqrt_abs_slabTime_sub_le p q
            linarith
          have hrpow : (1 : ℝ) ≤ dist p q ^ (α : ℝ) := Real.one_le_rpow hgt α.2
          calc ‖f (slabMk y t) - f (slabMk y τ)‖
              ≤ ‖f (slabMk y t)‖ + ‖f (slabMk y τ)‖ := norm_sub_le _ _
            _ ≤ slabSupNorm (fun s ↦ f s) + slabSupNorm (fun s ↦ f s) :=
                add_le_add (hsup _) (hsup _)
            _ = (2 * slabSupNorm fun s ↦ f s) * 1 := by ring
            _ ≤ (2 * slabSupNorm fun s ↦ f s) * dist p q ^ (α : ℝ) := by gcongr
            _ ≤ (2 * slabSupNorm (fun s ↦ f s) + unitTimeSemiNorm (α / 2) (fun s ↦ f s)) *
                dist p q ^ (α : ℝ) := by
              gcongr
              linarith
    have hsplit : f p - f q = (f (slabMk x t) - f (slabMk y t)) +
        (f (slabMk y t) - f (slabMk y τ)) := by
      have hp : slabMk x t = p := slabMk_slabSpace_slabTime p
      have hq : slabMk y τ = q := slabMk_slabSpace_slabTime q
      rw [← hp, ← hq]
      abel
    calc ‖f p - f q‖
        ≤ ‖f (slabMk x t) - f (slabMk y t)‖ + ‖f (slabMk y t) - f (slabMk y τ)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ (K : ℝ) * dist p q ^ (α : ℝ) := by
          have := add_le_add hsp htm
          refine this.trans_eq ?_
          change _ = (4 * slabSupNorm (fun s ↦ f s) + unitSpaceSemiNorm α (fun s ↦ f s) +
            unitTimeSemiNorm (α / 2) (fun s ↦ f s)) * dist p q ^ (α : ℝ)
          ring

private local instance instNormedAddCommGroupHessian {n : ℕ} :
    NormedAddCommGroup (Euc n →L[ℝ] Euc n →L[ℝ] ℝ) :=
  inferInstance

private local instance instNormedSpaceHessian {n : ℕ} :
    NormedSpace ℝ (Euc n →L[ℝ] Euc n →L[ℝ] ℝ) :=
  inferInstance

private theorem holder_lincomb_le {a0 a1 b0 b1 b2 : ℝ}
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (ha0 : a0 ≤ b0) (ha1 : a1 ≤ 4 * b0 + b1 + b2) :
    a0 + a1 ≤ 5 * (b0 + b1 + b2) := by
  linarith

private theorem xt_lincomb_le {x y z w t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x + y + (5 * w + 5 * t) ≤ 5 * x + 5 * y + 5 * z + 5 * w + 5 * t := by
  linarith

private theorem hess_par_lincomb {s0 s1 a b c M : ℝ} (hs0 : 0 ≤ s0) (_hs1 : 0 ≤ s1) (hM : 0 ≤ M)
    (ha : a ≤ M * s0) (hb : b ≤ M * s1) (hc : c ≤ M * s1) :
    a + b + c ≤ 2 * M * (s0 + s1) := by
  nlinarith

private theorem time_par_lincomb {s0 s1 a b c : ℝ} (hs0 : 0 ≤ s0)
    (ha : a ≤ s0) (hb : b ≤ s1) (hc : c ≤ s1) :
    a + b + c ≤ 2 * (s0 + s1) := by
  linarith

private theorem xt_upper_lincomb {v g h t M u : ℝ} (hM : 1 ≤ M)
    (hv : 0 ≤ v) (hg : 0 ≤ g) (hh : 0 ≤ h) (ht : 0 ≤ t) (hu : u = v + g + (h + t)) :
    v + g + 2 * M * h + 2 * t + (h + t) ≤ (4 + 3 * M) * u := by
  nlinarith

private theorem norm_spatialSecondFDerivL_le_five_mul {n : ℕ} {T : ℝ} (hT : 0 < T) (α : ℝ≥0)
    (u : XT n hT α) :
    ‖spatialSecondFDerivL u‖ ≤
      5 * paperParabolicNorm α (fun p ↦ bilinToFrob n (spatialSecondFDerivL u p)) := by
  let f : Slab n T → EuclideanSpace ℝ (Fin n × Fin n) :=
    fun p ↦ bilinToFrob n (spatialSecondFDerivL u p)
  have hhess_pt : ∀ q : Slab n T, ‖f q‖ ≤
      (n : ℝ) * ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ := fun q ↦
    (norm_bilinToFrob_le _).trans <| mul_le_mul_of_nonneg_left
      (by simpa only [HolderSpace.toBoundedContinuousFunction_apply] using
        (spatialSecondFDerivL u).toBoundedContinuousFunction.norm_coe_le_norm q)
      (Nat.cast_nonneg n)
  have hhess_sup : ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ ≤ slabSupNorm f := by
    refine (BoundedContinuousFunction.norm_le (slabSupNorm_nonneg _)).mpr fun p ↦ ?_
    change ‖(spatialSecondFDerivL u).toBoundedContinuousFunction p‖ ≤ _
    rw [HolderSpace.toBoundedContinuousFunction_apply]
    exact (norm_le_norm_bilinToFrob (spatialSecondFDerivL u p)).trans (le_slabSupNorm hhess_pt p)
  have hL : Continuous (bilinToFrob n) := by
    let L : (Euc n →L[ℝ] Euc n →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
      LinearMap.mkContinuous
        { toFun := bilinToFrob n
          map_add' := fun A B ↦ by ext ij; simp [bilinToFrob]
          map_smul' := fun c A ↦ by ext ij; simp [bilinToFrob] }
        n (norm_bilinToFrob_le (n := n))
    exact L.continuous
  have hf_cont : Continuous f := hL.comp (spatialSecondFDerivL u).continuous
  let hessFrobBCF : Slab n T →ᵇ EuclideanSpace ℝ (Fin n × Fin n) :=
    BoundedContinuousFunction.ofNormedAddCommGroup f hf_cont
      (n * ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖) hhess_pt
  have hhessFrob_mem : MemHolder α (hessFrobBCF : Slab n T → _) := by
    rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    have hhol := (spatialSecondFDerivL u).holderWith
    have hLh : HolderWith (n * nnHolderNorm α (spatialSecondFDerivL u : _ → _)) α f := by
      refine holderWith_of_norm_le fun p q ↦ ?_
      have hsub : f p - f q = bilinToFrob n (spatialSecondFDerivL u p - spatialSecondFDerivL u q) :=
        by ext ij; simp [f, bilinToFrob]
      rw [hsub]
      refine (norm_bilinToFrob_le _).trans ?_
      have hd := hhol.dist_le p q
      rw [dist_eq_norm] at hd
      calc (n : ℝ) * ‖spatialSecondFDerivL u p - spatialSecondFDerivL u q‖
          ≤ (n : ℝ) * (nnHolderNorm α (spatialSecondFDerivL u : _ → _) * dist p q ^ (α : ℝ)) := by
            gcongr
        _ = _ := by push_cast; ring
    exact hLh.memHolder
  let hessFrobHol : HolderSpace α (Slab n T) (EuclideanSpace ℝ (Fin n × Fin n)) :=
    HolderSpace.ofBoundedContinuousFunction hessFrobBCF hhessFrob_mem
  have hhessFrob_pt : ∀ p, hessFrobHol p = f p := fun p ↦ by
    dsimp only [hessFrobHol]
    rw [HolderSpace.ofBoundedContinuousFunction_apply]
    rfl
  have hhess_hol :
      (nnHolderNorm α (spatialSecondFDerivL u : _ → _) : ℝ) ≤
        (nnHolderNorm α (hessFrobHol : Slab n T → _) : ℝ) := by
    have hh := hessFrobHol.holderWith
    exact_mod_cast HolderWith.nnholderNorm_le <| holderWith_of_norm_le fun p q ↦ by
      have h1 : ‖spatialSecondFDerivL u p - spatialSecondFDerivL u q‖ ≤
          ‖hessFrobHol p - hessFrobHol q‖ := by
        have hsub : hessFrobHol p - hessFrobHol q =
            bilinToFrob n (spatialSecondFDerivL u p - spatialSecondFDerivL u q) := by
          rw [hhessFrob_pt p, hhessFrob_pt q]
          ext ij; simp [f, bilinToFrob]
        rw [hsub]
        exact norm_le_norm_bilinToFrob _
      exact h1.trans (by simpa [dist_eq_norm] using hh.dist_le p q)
  have hhess_par :
      (nnHolderNorm α (hessFrobHol : Slab n T → _) : ℝ) ≤
        4 * slabSupNorm f + unitSpaceSemiNorm α f + unitTimeSemiNorm (α / 2) f := by
    have hle := nnHolderNorm_le_paperParabolicNorm hT.le hessFrobHol
    simpa only [hhessFrob_pt] using hle
  have hsum := holder_lincomb_le
    (unitSpaceSemiNorm_nonneg α f) (unitTimeSemiNorm_nonneg (α / 2) f)
    hhess_sup (hhess_hol.trans hhess_par)
  rw [HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction]
  exact hsum

private theorem norm_timeDerivL_le_five_mul {n : ℕ} {T : ℝ} (hT : 0 < T) (α : ℝ≥0)
    (u : XT n hT α) :
    ‖timeDerivL u‖ ≤ 5 * paperParabolicNorm α (fun p ↦ timeDerivL u p) := by
  have htime_pt : ∀ q : Slab n T, ‖timeDerivL u q‖ ≤
      ‖(timeDerivL u).toBoundedContinuousFunction‖ := fun q ↦ by
    simpa only [HolderSpace.toBoundedContinuousFunction_apply] using
      (timeDerivL u).toBoundedContinuousFunction.norm_coe_le_norm q
  have htime_sup : ‖(timeDerivL u).toBoundedContinuousFunction‖ ≤
      slabSupNorm fun p ↦ timeDerivL u p :=
    (BoundedContinuousFunction.norm_le (slabSupNorm_nonneg _)).mpr fun p ↦ by
      rw [HolderSpace.toBoundedContinuousFunction_apply]
      exact le_slabSupNorm htime_pt p
  have htime_par := nnHolderNorm_le_paperParabolicNorm hT.le (timeDerivL u)
  have hsum := holder_lincomb_le
    (unitSpaceSemiNorm_nonneg α fun p ↦ timeDerivL u p)
    (unitTimeSemiNorm_nonneg (α / 2) fun p ↦ timeDerivL u p)
    htime_sup htime_par
  rw [HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction]
  exact hsum

private theorem unitTimeSemiNorm_gradVec_le {n : ℕ} {T : ℝ} (_hT : 0 < T) (α : ℝ≥0)
    (u : XT n _hT α) :
    unitTimeSemiNorm ((1 + α) / 2) (fun p ↦ gradVec u p) ≤
      ‖spatialSecondFDerivL u‖ + ‖timeDerivL u‖ := by
  have hlt : timeEHolderNorm ((1 + α) / 2) (spatialFDerivL u : _ → _) < ∞ :=
    timeEHolderNorm_spatialFDeriv_lt_top u
  have hstep :
      unitTimeSemiNorm ((1 + α) / 2) (fun p ↦ gradVec u p) ≤
        (timeEHolderNorm ((1 + α) / 2) (spatialFDerivL u : _ → _)).toReal := by
    refine csSup_le (insert_nonempty 0 _) ?_
    rintro q (rfl | ⟨x, t, τ, htτ, _, rfl⟩)
    · exact ENNReal.toReal_nonneg
    · have hslice := (eHolderNorm_le_timeEHolderNorm ((1 + α) / 2)
          (spatialFDerivL u : _ → _) x).trans_lt hlt
      have hmem := eHolderNorm_lt_top.1 hslice
      have hbd := hmem.holderWith.dist_le t τ
      have hn : ‖gradVec u (slabMk x t) - gradVec u (slabMk x τ)‖ =
          ‖spatialFDerivL u (slabMk x t) - spatialFDerivL u (slabMk x τ)‖ :=
        norm_gradVec_sub_eq u _ _
      have hne : (t : ℝ) - τ ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr htτ)
      have hpos : 0 < |(t : ℝ) - τ| ^ (((1 + α) / 2 : ℝ≥0) : ℝ) :=
        Real.rpow_pos_of_pos (abs_pos.mpr hne) _
      rw [div_le_iff₀ hpos, hn]
      have hnn : (nnHolderNorm ((1 + α) / 2)
            (fun s : Icc (0 : ℝ) T ↦ spatialFDerivL u (slabMk x s)) : ℝ) ≤
          (timeEHolderNorm ((1 + α) / 2) (spatialFDerivL u : _ → _)).toReal := by
        have hle : (nnHolderNorm ((1 + α) / 2)
              (fun s : Icc (0 : ℝ) T ↦ spatialFDerivL u (slabMk x s)) : ℝ≥0∞) ≤
            timeEHolderNorm ((1 + α) / 2) (spatialFDerivL u : _ → _) :=
          coe_nnHolderNorm_le_eHolderNorm.trans
            (eHolderNorm_le_timeEHolderNorm ((1 + α) / 2) (spatialFDerivL u : _ → _) x)
        simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono hlt.ne hle
      have hdist : dist t τ = |(t : ℝ) - τ| := Real.dist_eq t τ
      calc ‖spatialFDerivL u (slabMk x t) - spatialFDerivL u (slabMk x τ)‖
          ≤ (nnHolderNorm ((1 + α) / 2)
              (fun s : Icc (0 : ℝ) T ↦ spatialFDerivL u (slabMk x s)) : ℝ) *
              dist t τ ^ (((1 + α) / 2 : ℝ≥0) : ℝ) := by
            simpa [dist_eq_norm] using hbd
        _ ≤ (timeEHolderNorm ((1 + α) / 2) (spatialFDerivL u : _ → _)).toReal *
              |(t : ℝ) - τ| ^ (((1 + α) / 2 : ℝ≥0) : ℝ) := by
            rw [hdist]; gcongr
  exact hstep.trans (u.toReal_timeEHolderNorm_spatialFDeriv_le)

private theorem paperXTNorm_upper_bound {n : ℕ} {T : ℝ} (hT : 0 < T) (α : ℝ≥0)
    (u : XT n hT α) :
    paperXTNorm u ≤ (4 + 3 * max 1 (n : ℝ)) * ‖u‖ := by
  let M : ℝ := max 1 (n : ℝ)
  have hM : 1 ≤ M := le_max_left _ _
  let Mnn : ℝ≥0 := ⟨M, le_trans zero_le_one hM⟩
  have hMnn_coe : (Mnn : ℝ) = M := rfl
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have hval : spatialSupNorm u = ‖valueL u‖ := spatialSupNorm_eq u
  have hgrad : gradSupNorm u = ‖spatialFDerivL u‖ := gradSupNorm_eq u
  have hhess_sup : slabSupNorm (fun p ↦ bilinToFrob n (spatialSecondFDerivL u p)) ≤
      M * ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ := by
    refine slabSupNorm_le hT.le fun p ↦ ?_
    refine (norm_bilinToFrob_le _).trans ?_
    have h1 : (n : ℝ) ≤ M := le_max_right _ _
    calc (n : ℝ) * ‖spatialSecondFDerivL u p‖
        ≤ M * ‖spatialSecondFDerivL u p‖ := by gcongr
      _ ≤ M * ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ := by
          gcongr
          simpa only [HolderSpace.toBoundedContinuousFunction_apply] using
            (spatialSecondFDerivL u).toBoundedContinuousFunction.norm_coe_le_norm p
  have hhess_semi : ∀ K : ℝ≥0,
      (nnHolderNorm α (spatialSecondFDerivL u : _ → _) : ℝ) ≤ K →
      unitSpaceSemiNorm α (fun p ↦ bilinToFrob n (spatialSecondFDerivL u p)) ≤ M * K ∧
        unitTimeSemiNorm (α / 2) (fun p ↦ bilinToFrob n (spatialSecondFDerivL u p)) ≤ M * K := by
    intro K hK
    have hv : HolderWith (Mnn * K) α
        (fun p : Slab n T ↦ bilinToFrob n (spatialSecondFDerivL u p)) := by
      refine holderWith_of_norm_le fun p q ↦ ?_
      have hsub : bilinToFrob n (spatialSecondFDerivL u p) -
          bilinToFrob n (spatialSecondFDerivL u q) =
          bilinToFrob n (spatialSecondFDerivL u p - spatialSecondFDerivL u q) := by
        ext ij; simp [bilinToFrob]
      rw [hsub]
      have hd := (spatialSecondFDerivL u).holderWith.dist_le p q
      rw [dist_eq_norm] at hd
      calc ‖bilinToFrob n (spatialSecondFDerivL u p - spatialSecondFDerivL u q)‖
          ≤ (n : ℝ) * ‖spatialSecondFDerivL u p - spatialSecondFDerivL u q‖ :=
            norm_bilinToFrob_le _
        _ ≤ M * ‖spatialSecondFDerivL u p - spatialSecondFDerivL u q‖ := by
            gcongr; exact le_max_right _ _
        _ ≤ M * (nnHolderNorm α (spatialSecondFDerivL u : _ → _) * dist p q ^ (α : ℝ)) := by
            gcongr
        _ ≤ M * ((K : ℝ) * dist p q ^ (α : ℝ)) := by gcongr
        _ = ((Mnn * K : ℝ≥0) : ℝ) * dist p q ^ (α : ℝ) := by
            rw [NNReal.coe_mul, hMnn_coe]; ring
    exact ⟨unitSpaceSemiNorm_le_of_holderWith hv, unitTimeSemiNorm_le_of_holderWith hv⟩
  have hhess_s := hhess_semi _ le_rfl
  have hhess_par :
      paperParabolicNorm α (fun p ↦ bilinToFrob n (spatialSecondFDerivL u p)) ≤
        2 * M * ‖spatialSecondFDerivL u‖ := by
    have h1 := hess_par_lincomb (norm_nonneg _)
      (NNReal.coe_nonneg (nnHolderNorm α (spatialSecondFDerivL u : _ → _)))
      hM0 hhess_sup hhess_s.1 hhess_s.2
    rw [HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction]
    exact h1
  have htime_sup : slabSupNorm (fun p ↦ timeDerivL u p) ≤
      ‖(timeDerivL u).toBoundedContinuousFunction‖ :=
    slabSupNorm_le hT.le fun p ↦ by
      simpa only [HolderSpace.toBoundedContinuousFunction_apply] using
        (timeDerivL u).toBoundedContinuousFunction.norm_coe_le_norm p
  have htime_s :
      unitSpaceSemiNorm α (fun p ↦ timeDerivL u p) ≤
        (nnHolderNorm α (timeDerivL u : _ → _) : ℝ) :=
    unitSpaceSemiNorm_le_of_holderWith (timeDerivL u).holderWith
  have htime_t :
      unitTimeSemiNorm (α / 2) (fun p ↦ timeDerivL u p) ≤
        (nnHolderNorm α (timeDerivL u : _ → _) : ℝ) :=
    unitTimeSemiNorm_le_of_holderWith (timeDerivL u).holderWith
  have htime_par : paperParabolicNorm α (fun p ↦ timeDerivL u p) ≤ 2 * ‖timeDerivL u‖ := by
    have h1 := time_par_lincomb (norm_nonneg _) htime_sup htime_s htime_t
    rw [HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction]
    exact h1
  have hgrad_time := unitTimeSemiNorm_gradVec_le hT α u
  have hmain :
      paperXTNorm u ≤
        ‖valueL u‖ + ‖spatialFDerivL u‖ + 2 * M * ‖spatialSecondFDerivL u‖ + 2 * ‖timeDerivL u‖ +
          (‖spatialSecondFDerivL u‖ + ‖timeDerivL u‖) := by
    dsimp only [paperXTNorm]
    rw [hval, hgrad]
    have hsum :
        ‖valueL u‖ + ‖spatialFDerivL u‖ +
            paperParabolicNorm α (fun p ↦ bilinToFrob n (spatialSecondFDerivL u p)) +
            paperParabolicNorm α (fun p ↦ timeDerivL u p) +
            unitTimeSemiNorm ((1 + α) / 2) (fun p ↦ gradVec u p) ≤
          ‖valueL u‖ + ‖spatialFDerivL u‖ + 2 * M * ‖spatialSecondFDerivL u‖ + 2 * ‖timeDerivL u‖ +
            (‖spatialSecondFDerivL u‖ + ‖timeDerivL u‖) :=
      add_le_add (add_le_add (add_le_add (add_le_add le_rfl le_rfl) hhess_par) htime_par)
        hgrad_time
    simpa only [add_assoc] using hsum
  exact hmain.trans (xt_upper_lincomb hM (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) u.norm_eq)

/-- Equivalence between the Section 2.1 norm `paperXTNorm` and the `TauCeti` norm on `X_T`. -/
theorem paperXTNorm_equiv_norm {n : ℕ} {T : ℝ} (hT : 0 < T) (α : ℝ≥0) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ u : XT n hT α, c₁ * ‖u‖ ≤ paperXTNorm u ∧ paperXTNorm u ≤ c₂ * ‖u‖ := by
  let M : ℝ := max 1 (n : ℝ)
  have hM : 1 ≤ M := le_max_left _ _
  let c₁ : ℝ := 1 / (5 * M)
  let c₂ : ℝ := 4 + 3 * M
  refine ⟨c₁, c₂, by positivity, by positivity, fun u ↦ ⟨?_, paperXTNorm_upper_bound hT α u⟩⟩
  · have hval : ‖valueL u‖ = spatialSupNorm u := (spatialSupNorm_eq u).symm
    have hgrad : ‖spatialFDerivL u‖ = gradSupNorm u := (gradSupNorm_eq u).symm
    have hhess_full := norm_spatialSecondFDerivL_le_five_mul hT α u
    have htime_full := norm_timeDerivL_le_five_mul hT α u
    have hnorm : ‖u‖ ≤ 5 * paperXTNorm u := by
      rw [u.norm_eq]
      have h0_s : 0 ≤ spatialSupNorm u := hval ▸ norm_nonneg _
      have h0_g : 0 ≤ gradSupNorm u := hgrad ▸ norm_nonneg _
      have h0_gt : 0 ≤ unitTimeSemiNorm ((1 + α) / 2) (fun p ↦ gradVec u p) :=
        unitTimeSemiNorm_nonneg _ _
      calc ‖valueL u‖ + ‖spatialFDerivL u‖ + (‖spatialSecondFDerivL u‖ + ‖timeDerivL u‖)
          ≤ spatialSupNorm u + gradSupNorm u +
              (5 * paperParabolicNorm α (fun p ↦ bilinToFrob n (spatialSecondFDerivL u p)) +
                5 * paperParabolicNorm α (fun p ↦ timeDerivL u p)) := by
            rw [hval, hgrad]
            exact add_le_add le_rfl (add_le_add hhess_full htime_full)
        _ ≤ 5 * spatialSupNorm u + 5 * gradSupNorm u +
              5 * unitTimeSemiNorm ((1 + α) / 2) (fun p ↦ gradVec u p) +
              5 * paperParabolicNorm α (fun p ↦ bilinToFrob n (spatialSecondFDerivL u p)) +
              5 * paperParabolicNorm α (fun p ↦ timeDerivL u p) :=
            xt_lincomb_le h0_s h0_g h0_gt
        _ = 5 * paperXTNorm u := by dsimp only [paperXTNorm]; ring
    have hxt0 : 0 ≤ paperXTNorm u := by linarith [norm_nonneg u]
    have h5M_pos : 0 < 5 * M := by positivity
    calc c₁ * ‖u‖ = ‖u‖ / (5 * M) := by dsimp [c₁]; rw [one_div, mul_comm, ← div_eq_mul_inv]
      _ ≤ (5 * paperXTNorm u) / (5 * M) := div_le_div_of_nonneg_right hnorm h5M_pos.le
      _ ≤ (5 * M * paperXTNorm u) / (5 * M) := by
          refine div_le_div_of_nonneg_right ?_ h5M_pos.le
          nlinarith
      _ = paperXTNorm u := by
          rw [mul_comm (5 * M) (paperXTNorm u)]
          exact mul_div_cancel_right₀ (paperXTNorm u) h5M_pos.ne'

/-! ### Parabolic Hölder Composition and Time-Exponential Factor -/

/-- Parabolic Hölder composition on a slab: if `v : Slab n T → Euc m` satisfies `‖v p‖ ≤ R` and
`α`-Hölder bound `‖v p - v q‖ ≤ C_v * dist p q ^ α` (with `0 ≤ α ≤ 1`), and `Φ : Euc n → Euc m → G`
is bounded and Lipschitz on `ℝⁿ × B̄(0, R)`, then `p ↦ Φ (slabSpace p) (v p)` lies in
`HolderSpace α (Slab n T) G` with explicit norm bound `M + max (2 * M) (L * (1 + C_v))`. -/
def holderSpaceOfSlabLip {n m : ℕ} {T : ℝ} {α : ℝ≥0} (hα1 : α ≤ 1)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v : Slab n T → Euc m) (Φ : Euc n → Euc m → G)
    (R M L C_v : ℝ) (hM0 : 0 ≤ M) (hL0 : 0 ≤ L) (_hCv0 : 0 ≤ C_v)
    (hv_cont : Continuous v)
    (hv_bdd : ∀ p, ‖v p‖ ≤ R)
    (hv_hol : ∀ p q, ‖v p - v q‖ ≤ C_v * dist p q ^ (α : ℝ))
    (hΦ_bdd : ∀ x z, ‖z‖ ≤ R → ‖Φ x z‖ ≤ M)
    (hΦ_lip : ∀ x y z w, ‖z‖ ≤ R → ‖w‖ ≤ R → ‖Φ x z - Φ y w‖ ≤ L * (‖x - y‖ + ‖z - w‖)) :
    HolderSpace α (Slab n T) G :=
  let K : ℝ≥0 := ⟨max (2 * M) (L * (1 + C_v)), le_max_of_le_left (by linarith)⟩
  have hhol : HolderWith K α (fun p : Slab n T ↦ Φ (slabSpace p) (v p)) := by
    refine holderWith_of_norm_le fun p q ↦ ?_
    by_cases hpq : dist p q ≤ 1
    · have hx : ‖slabSpace p - slabSpace q‖ ≤ dist p q ^ (α : ℝ) := by
        have hdx : ‖slabSpace p - slabSpace q‖ ≤ dist p q := by
          simpa [dist_eq_norm] using dist_slabSpace_le p q
        by_cases h0 : dist p q = 0
        · have hzero : ‖slabSpace p - slabSpace q‖ = 0 :=
            le_antisymm (hdx.trans_eq h0) (norm_nonneg _)
          rw [hzero]
          exact Real.rpow_nonneg dist_nonneg _
        · have hpos : 0 < dist p q := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
          calc ‖slabSpace p - slabSpace q‖ ≤ dist p q := hdx
            _ = dist p q ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ dist p q ^ (α : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos hpq hα1
      calc ‖Φ (slabSpace p) (v p) - Φ (slabSpace q) (v q)‖
          ≤ L * (‖slabSpace p - slabSpace q‖ + ‖v p - v q‖) :=
            hΦ_lip _ _ _ _ (hv_bdd p) (hv_bdd q)
        _ ≤ L * (dist p q ^ (α : ℝ) + C_v * dist p q ^ (α : ℝ)) := by
            gcongr; exact hv_hol p q
        _ = (L * (1 + C_v)) * dist p q ^ (α : ℝ) := by ring
        _ ≤ (K : ℝ) * dist p q ^ (α : ℝ) := by
            gcongr; exact le_max_right _ _
    · have hgt : (1 : ℝ) ≤ dist p q := (not_le.mp hpq).le
      have hrpow : (1 : ℝ) ≤ dist p q ^ (α : ℝ) := Real.one_le_rpow hgt α.2
      calc ‖Φ (slabSpace p) (v p) - Φ (slabSpace q) (v q)‖
          ≤ ‖Φ (slabSpace p) (v p)‖ + ‖Φ (slabSpace q) (v q)‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hΦ_bdd _ _ (hv_bdd p)) (hΦ_bdd _ _ (hv_bdd q))
        _ = (2 * M) * 1 := by ring
        _ ≤ (2 * M) * dist p q ^ (α : ℝ) := by gcongr
        _ ≤ (K : ℝ) * dist p q ^ (α : ℝ) := by
            gcongr; exact le_max_left _ _
  have hcont : Continuous (fun p : Slab n T ↦ Φ (slabSpace p) (v p)) := by
    rw [Metric.continuous_iff]
    intro p ε hε
    let η : ℝ := ε / (2 * (L + 1))
    have hη : 0 < η := by positivity
    rcases Metric.continuous_iff.mp hv_cont p η hη with ⟨δv, hδv, hv_near⟩
    refine ⟨min η δv, lt_min hη hδv, fun q hq ↦ ?_⟩
    have h1 : dist q p < η := hq.trans_le (min_le_left _ _)
    have h2 : dist (v q) (v p) < η := hv_near q (hq.trans_le (min_le_right _ _))
    have hx : ‖slabSpace q - slabSpace p‖ < η :=
      (dist_slabSpace_le q p).trans_lt h1 |> fun h ↦ by simpa [dist_eq_norm] using h
    have hv' : ‖v q - v p‖ < η := by simpa [dist_eq_norm] using h2
    calc dist (Φ (slabSpace q) (v q)) (Φ (slabSpace p) (v p))
        = ‖Φ (slabSpace q) (v q) - Φ (slabSpace p) (v p)‖ := dist_eq_norm _ _
      _ ≤ L * (‖slabSpace q - slabSpace p‖ + ‖v q - v p‖) :=
          hΦ_lip _ _ _ _ (hv_bdd q) (hv_bdd p)
      _ ≤ L * (η + η) := by gcongr
      _ < (L + 1) * (2 * η) := by nlinarith [show 0 < η from hη]
      _ = ε := by dsimp [η]; field_simp
  let gBCF : Slab n T →ᵇ G :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun p ↦ Φ (slabSpace p) (v p))
      hcont M fun p ↦ hΦ_bdd _ _ (hv_bdd p)
  have hg : MemHolder α (gBCF : Slab n T → G) := by
    rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    exact hhol.memHolder
  HolderSpace.ofBoundedContinuousFunction gBCF hg

@[simp]
theorem holderSpaceOfSlabLip_apply {n m : ℕ} {T : ℝ} {α : ℝ≥0} (hα1 : α ≤ 1)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v : Slab n T → Euc m) (Φ : Euc n → Euc m → G)
    (R M L C_v : ℝ) (hM0 : 0 ≤ M) (hL0 : 0 ≤ L) (hCv0 : 0 ≤ C_v)
    (hv_cont : Continuous v) (hv_bdd : ∀ p, ‖v p‖ ≤ R)
    (hv_hol : ∀ p q, ‖v p - v q‖ ≤ C_v * dist p q ^ (α : ℝ))
    (hΦ_bdd : ∀ x z, ‖z‖ ≤ R → ‖Φ x z‖ ≤ M)
    (hΦ_lip : ∀ x y z w, ‖z‖ ≤ R → ‖w‖ ≤ R → ‖Φ x z - Φ y w‖ ≤ L * (‖x - y‖ + ‖z - w‖))
    (p : Slab n T) :
    holderSpaceOfSlabLip hα1 v Φ R M L C_v hM0 hL0 hCv0 hv_cont hv_bdd hv_hol hΦ_bdd hΦ_lip p =
      Φ (slabSpace p) (v p) := by
  unfold holderSpaceOfSlabLip
  dsimp only
  rw [HolderSpace.ofBoundedContinuousFunction_apply,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup]

theorem norm_holderSpaceOfSlabLip_le {n m : ℕ} {T : ℝ} {α : ℝ≥0} (hα1 : α ≤ 1)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v : Slab n T → Euc m) (Φ : Euc n → Euc m → G)
    (R M L C_v : ℝ) (hM0 : 0 ≤ M) (hL0 : 0 ≤ L) (hCv0 : 0 ≤ C_v)
    (hv_cont : Continuous v) (hv_bdd : ∀ p, ‖v p‖ ≤ R)
    (hv_hol : ∀ p q, ‖v p - v q‖ ≤ C_v * dist p q ^ (α : ℝ))
    (hΦ_bdd : ∀ x z, ‖z‖ ≤ R → ‖Φ x z‖ ≤ M)
    (hΦ_lip : ∀ x y z w, ‖z‖ ≤ R → ‖w‖ ≤ R → ‖Φ x z - Φ y w‖ ≤ L * (‖x - y‖ + ‖z - w‖)) :
    ‖holderSpaceOfSlabLip hα1 v Φ R M L C_v hM0 hL0 hCv0 hv_cont hv_bdd hv_hol hΦ_bdd hΦ_lip‖ ≤
      M + max (2 * M) (L * (1 + C_v)) := by
  let K : ℝ≥0 := ⟨max (2 * M) (L * (1 + C_v)), le_max_of_le_left (by linarith)⟩
  calc ‖holderSpaceOfSlabLip hα1 v Φ R M L C_v hM0 hL0 hCv0 hv_cont hv_bdd hv_hol hΦ_bdd hΦ_lip‖
      ≤ M + (K : ℝ) := by
        refine HolderSpace.norm_le_of_norm_le_of_holderWith (K := K) hM0
          (fun p ↦ by rw [holderSpaceOfSlabLip_apply]; exact hΦ_bdd _ _ (hv_bdd p)) ?_
        refine holderWith_of_norm_le fun p q ↦ ?_
        simp only [holderSpaceOfSlabLip_apply]
        by_cases hpq : dist p q ≤ 1
        · have hx : ‖slabSpace p - slabSpace q‖ ≤ dist p q ^ (α : ℝ) := by
            have hdx : ‖slabSpace p - slabSpace q‖ ≤ dist p q := by
              simpa [dist_eq_norm] using dist_slabSpace_le p q
            by_cases h0 : dist p q = 0
            · have hzero : ‖slabSpace p - slabSpace q‖ = 0 :=
                le_antisymm (hdx.trans_eq h0) (norm_nonneg _)
              rw [hzero]
              exact Real.rpow_nonneg dist_nonneg _
            · have hpos : 0 < dist p q := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
              calc ‖slabSpace p - slabSpace q‖ ≤ dist p q := hdx
                _ = dist p q ^ (1 : ℝ) := (Real.rpow_one _).symm
                _ ≤ dist p q ^ (α : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos hpq hα1
          calc ‖Φ (slabSpace p) (v p) - Φ (slabSpace q) (v q)‖
              ≤ L * (‖slabSpace p - slabSpace q‖ + ‖v p - v q‖) :=
                hΦ_lip _ _ _ _ (hv_bdd p) (hv_bdd q)
            _ ≤ L * (dist p q ^ (α : ℝ) + C_v * dist p q ^ (α : ℝ)) := by
                gcongr; exact hv_hol p q
            _ = (L * (1 + C_v)) * dist p q ^ (α : ℝ) := by ring
            _ ≤ (K : ℝ) * dist p q ^ (α : ℝ) := by gcongr; exact le_max_right _ _
        · have hgt : (1 : ℝ) ≤ dist p q := (not_le.mp hpq).le
          have hrpow : (1 : ℝ) ≤ dist p q ^ (α : ℝ) := Real.one_le_rpow hgt α.2
          calc ‖Φ (slabSpace p) (v p) - Φ (slabSpace q) (v q)‖
              ≤ ‖Φ (slabSpace p) (v p)‖ + ‖Φ (slabSpace q) (v q)‖ := norm_sub_le _ _
            _ ≤ M + M := add_le_add (hΦ_bdd _ _ (hv_bdd p)) (hΦ_bdd _ _ (hv_bdd q))
            _ = (2 * M) * 1 := by ring
            _ ≤ (2 * M) * dist p q ^ (α : ℝ) := by gcongr
            _ ≤ (K : ℝ) * dist p q ^ (α : ℝ) := by gcongr; exact le_max_left _ _
    _ = M + max (2 * M) (L * (1 + C_v)) := rfl

private theorem abs_exp_neg_mul_le {T : ℝ} (C t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    Real.exp (-C * t) ≤ Real.exp (|C| * T) := by
  refine Real.exp_le_exp.mpr ?_
  calc -C * t ≤ |(-C * t)| := le_abs_self _
    _ = |C| * |t| := by rw [abs_mul, abs_neg]
    _ = |C| * t := by rw [abs_of_nonneg ht0]
    _ ≤ |C| * T := by gcongr

private theorem abs_exp_neg_mul_sub_le {T : ℝ} (C s t : ℝ) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |Real.exp (-C * s) - Real.exp (-C * t)| ≤ |C| * Real.exp (|C| * T) * |s - t| := by
  rcases le_total s t with hst | hts
  · rcases eq_or_lt_of_le hst with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun τ : ℝ ↦ Real.exp (-C * τ)) (Icc s t) :=
        (continuous_const.mul continuous_id).rexp.continuousOn
      have hdiff : ∀ τ ∈ Ioo s t,
          HasDerivAt (fun τ : ℝ ↦ Real.exp (-C * τ)) (-C * Real.exp (-C * τ)) τ := fun τ _ ↦
        ((Real.hasDerivAt_exp (-C * τ)).comp τ ((hasDerivAt_id τ).const_mul (-C))).congr_deriv
          (by ring)
      rcases exists_hasDerivAt_eq_slope (fun τ : ℝ ↦ Real.exp (-C * τ))
          (fun τ ↦ -C * Real.exp (-C * τ)) hlt hcont hdiff with ⟨ξ, hξ, hslope⟩
      have hξ0 : 0 ≤ ξ := hs.1.trans hξ.1.le
      have hξT : ξ ≤ T := hξ.2.le.trans ht.2
      have hne : t - s ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have heq : Real.exp (-C * t) - Real.exp (-C * s) = (-C * Real.exp (-C * ξ)) * (t - s) := by
        rw [hslope, div_mul_cancel₀ _ hne]
      rw [abs_sub_comm, heq, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
        abs_sub_comm t s]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_exp_neg_mul_le C ξ hξ0 hξT) (abs_nonneg C))
        (abs_nonneg _)
  · rcases eq_or_lt_of_le hts with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun τ : ℝ ↦ Real.exp (-C * τ)) (Icc t s) :=
        (continuous_const.mul continuous_id).rexp.continuousOn
      have hdiff : ∀ τ ∈ Ioo t s,
          HasDerivAt (fun τ : ℝ ↦ Real.exp (-C * τ)) (-C * Real.exp (-C * τ)) τ := fun τ _ ↦
        ((Real.hasDerivAt_exp (-C * τ)).comp τ ((hasDerivAt_id τ).const_mul (-C))).congr_deriv
          (by ring)
      rcases exists_hasDerivAt_eq_slope (fun τ : ℝ ↦ Real.exp (-C * τ))
          (fun τ ↦ -C * Real.exp (-C * τ)) hlt hcont hdiff with ⟨ξ, hξ, hslope⟩
      have hξ0 : 0 ≤ ξ := ht.1.trans hξ.1.le
      have hξT : ξ ≤ T := hξ.2.le.trans hs.2
      have hne : s - t ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have heq : Real.exp (-C * s) - Real.exp (-C * t) = (-C * Real.exp (-C * ξ)) * (s - t) := by
        rw [hslope, div_mul_cancel₀ _ hne]
      rw [heq, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_exp_neg_mul_le C ξ hξ0 hξT) (abs_nonneg C))
        (abs_nonneg _)

private theorem expTimeU_continuous {n : ℕ} {T : ℝ} (C : ℝ) :
    Continuous (fun p : Slab n T ↦ Real.exp (-C * slabTimeVal p)) :=
  (continuous_const.mul (continuous_subtype_val.comp continuous_slabTime)).rexp

private theorem expTimeUt_continuous {n : ℕ} {T : ℝ} (C : ℝ) :
    Continuous (fun p : Slab n T ↦ -C * Real.exp (-C * slabTimeVal p)) :=
  continuous_const.mul (expTimeU_continuous C)

private def expTimeUBCF {n : ℕ} {T : ℝ} (_hT : 0 < T) (C : ℝ) : Slab n T →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p : Slab n T ↦ Real.exp (-C * slabTimeVal p))
    (expTimeU_continuous C) (Real.exp (|C| * T))
    fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact abs_exp_neg_mul_le C (slabTimeVal p) (slabTime p).2.1 (slabTime p).2.2

@[simp]
private theorem expTimeUBCF_apply {n : ℕ} {T : ℝ} (hT : 0 < T) (C : ℝ) (p : Slab n T) :
    expTimeUBCF (n := n) hT C p = Real.exp (-C * slabTimeVal p) := rfl

private def expTimeUtHol {n : ℕ} {T : ℝ} (_hT : 0 < T) {α : ℝ≥0} (hα1 : α ≤ 1) (C : ℝ) :
    HolderSpace α (Slab n T) ℝ :=
  let B : ℝ := Real.exp (|C| * T)
  let M : ℝ := |C| * B
  let L : ℝ := |C| ^ 2 * B
  let K : ℝ≥0 := ⟨max (2 * M) L, le_max_of_le_left (by positivity)⟩
  let utBCF : Slab n T →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : Slab n T ↦ -C * Real.exp (-C * slabTimeVal p))
      (expTimeUt_continuous C) M
      fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
        dsimp only [M, B]
        exact mul_le_mul_of_nonneg_left
          (abs_exp_neg_mul_le C (slabTimeVal p) (slabTime p).2.1 (slabTime p).2.2)
          (abs_nonneg C)
  have hut_mem : MemHolder α (utBCF : Slab n T → ℝ) := by
    rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    refine (holderWith_of_norm_le (C := K) (r := α) fun p q ↦ ?_).memHolder
    by_cases hpq : dist p q ≤ 1
    · have htime : |slabTimeVal p - slabTimeVal q| ≤ dist p q ^ (α : ℝ) := by
        have hle := abs_slabTime_sub_le_of_dist_le_one p q hpq
        by_cases h0 : dist p q = 0
        · have hzero : |slabTimeVal p - slabTimeVal q| = 0 :=
            le_antisymm (hle.trans_eq h0) (abs_nonneg _)
          rw [hzero]
          exact Real.rpow_nonneg dist_nonneg _
        · have hpos : 0 < dist p q := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
          calc |slabTimeVal p - slabTimeVal q| ≤ dist p q := hle
            _ = dist p q ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ dist p q ^ (α : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos hpq hα1
      have hsub := abs_exp_neg_mul_sub_le C (slabTimeVal p) (slabTimeVal q)
        (slabTime p).2 (slabTime q).2
      calc ‖(-C * Real.exp (-C * slabTimeVal p)) - (-C * Real.exp (-C * slabTimeVal q))‖
          = |C| * |Real.exp (-C * slabTimeVal p) - Real.exp (-C * slabTimeVal q)| := by
            rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_neg]
        _ ≤ |C| * (|C| * B * |slabTimeVal p - slabTimeVal q|) := by gcongr
        _ = L * |slabTimeVal p - slabTimeVal q| := by dsimp [L]; ring
        _ ≤ L * dist p q ^ (α : ℝ) := by gcongr
        _ ≤ (K : ℝ) * dist p q ^ (α : ℝ) := by gcongr; exact le_max_right _ _
    · have hgt : (1 : ℝ) ≤ dist p q := (not_le.mp hpq).le
      have hrpow : (1 : ℝ) ≤ dist p q ^ (α : ℝ) := Real.one_le_rpow hgt α.2
      have hp : ‖-C * Real.exp (-C * slabTimeVal p)‖ ≤ M := by
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
        dsimp only [M, B]
        exact mul_le_mul_of_nonneg_left
          (abs_exp_neg_mul_le C (slabTimeVal p) (slabTime p).2.1 (slabTime p).2.2)
          (abs_nonneg C)
      have hq : ‖-C * Real.exp (-C * slabTimeVal q)‖ ≤ M := by
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
        dsimp only [M, B]
        exact mul_le_mul_of_nonneg_left
          (abs_exp_neg_mul_le C (slabTimeVal q) (slabTime q).2.1 (slabTime q).2.2)
          (abs_nonneg C)
      calc ‖(-C * Real.exp (-C * slabTimeVal p)) - (-C * Real.exp (-C * slabTimeVal q))‖
          ≤ ‖-C * Real.exp (-C * slabTimeVal p)‖ + ‖-C * Real.exp (-C * slabTimeVal q)‖ :=
            norm_sub_le _ _
        _ ≤ M + M := add_le_add hp hq
        _ = (2 * M) * 1 := by ring
        _ ≤ (2 * M) * dist p q ^ (α : ℝ) := by gcongr
        _ ≤ (K : ℝ) * dist p q ^ (α : ℝ) := by gcongr; exact le_max_left _ _
  HolderSpace.ofBoundedContinuousFunction utBCF hut_mem

@[simp]
private theorem expTimeUtHol_apply {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα1 : α ≤ 1)
    (C : ℝ) (p : Slab n T) :
    expTimeUtHol (n := n) hT hα1 C p = -C * Real.exp (-C * slabTimeVal p) := by
  rw [expTimeUtHol, HolderSpace.ofBoundedContinuousFunction_apply]
  rfl

/-- The time-exponential factor `(x, t) ↦ exp(-C * t)` as an element of `X_T`. -/
def expTimeParabolic {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα1 : α ≤ 1) (C : ℝ) :
    XT n hT α :=
  ParabolicC2HolderSpace.mk (expTimeUBCF hT C) 0 0 (expTimeUtHol hT hα1 C)
    (fun t x ↦ by
      have hfn :
          (fun y : Euc n ↦ expTimeUBCF hT C (slabMk y t)) = fun _ ↦ Real.exp (-C * (t : ℝ)) := by
        ext y
        simp [slabTimeVal_slabMk]
      rw [hfn]
      exact hasFDerivAt_const (x := x) _)
    (fun _ x ↦ by simpa using hasFDerivAt_const (x := x) (c := (0 : Euc n →L[ℝ] ℝ)))
    (fun x t ↦ by
      have hev :
          timeExtension hT.le (expTimeUBCF hT C) x =ᶠ[𝓝[Icc (0 : ℝ) T] (t : ℝ)]
            fun s : ℝ ↦ Real.exp (-C * s) := by
        refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
        simp [timeExtension_def, slabTimeVal, projIcc_of_mem hT.le hs]
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-C * s)) (-C * Real.exp (-C * (t : ℝ))) t :=
        ((Real.hasDerivAt_exp (-C * (t : ℝ))).comp (t : ℝ)
          ((hasDerivAt_id (t : ℝ)).const_mul (-C))).congr_deriv (by ring)
      rw [expTimeUtHol_apply, slabTimeVal_slabMk]
      exact hd.hasDerivWithinAt.congr_of_eventuallyEq hev (by
        simp [slabTimeVal_slabMk]))

@[simp]
theorem expTimeParabolic_apply {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα1 : α ≤ 1)
    (C : ℝ) (p : Slab n T) :
    expTimeParabolic (n := n) hT hα1 C p = Real.exp (-C * slabTimeVal p) := by
  rw [expTimeParabolic, mk_apply, expTimeUBCF_apply]

@[simp]
theorem spatialFDerivL_expTimeParabolic {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα1 : α ≤ 1)
    (C : ℝ) :
    spatialFDerivL (expTimeParabolic (n := n) hT hα1 C) = 0 := by
  rw [expTimeParabolic, spatialFDerivL_mk]

@[simp]
theorem gradVec_expTimeParabolic {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα1 : α ≤ 1)
    (C : ℝ) (p : Slab n T) :
    gradVec (expTimeParabolic (n := n) hT hα1 C) p = 0 := by
  simp [gradVec]

@[simp]
theorem spatialSecondFDerivL_expTimeParabolic {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0}
    (hα1 : α ≤ 1) (C : ℝ) :
    spatialSecondFDerivL (expTimeParabolic (n := n) hT hα1 C) = 0 := by
  rw [expTimeParabolic, spatialSecondFDerivL_mk]

@[simp]
theorem laplVal_expTimeParabolic {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα1 : α ≤ 1)
    (C : ℝ) (p : Slab n T) :
    laplVal (expTimeParabolic (n := n) hT hα1 C) p = 0 := by
  simp [laplVal]

@[simp]
theorem timeDerivL_expTimeParabolic {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα1 : α ≤ 1)
    (C : ℝ) (p : Slab n T) :
    timeDerivL (expTimeParabolic (n := n) hT hα1 C) p = -C * Real.exp (-C * slabTimeVal p) := by
  rw [expTimeParabolic, timeDerivL_mk, expTimeUtHol_apply]

/-- The time-exponential factor `(x, t) ↦ exp(-C * t)` as a Hölder field. -/
def expTimeHolder {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα1 : α ≤ 1) (C : ℝ) :
    HolderSpace α (Slab n T) ℝ :=
  valueHolderL hα1 (expTimeParabolic hT hα1 C)

@[simp]
theorem expTimeHolder_apply {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα1 : α ≤ 1)
    (C : ℝ) (p : Slab n T) :
    expTimeHolder (n := n) hT hα1 C p = Real.exp (-C * slabTimeVal p) := by
  simp [expTimeHolder, valueHolderL_apply]

/-! ### Identity Diffusion Matrix and Linear Parabolic Operator Bridge -/

/-- Constant identity second-order coefficient matrix `(I)_{ij} = δ_{ij}`. -/
def idCoeff (n : ℕ) {T : ℝ} (α : ℝ≥0) :
    Fin n → Fin n → HolderSpace α (Slab n T) ℝ :=
  fun i j ↦ HolderSpace.const ((1 : Matrix (Fin n) (Fin n) ℝ) i j)

@[simp]
theorem idCoeff_apply {n : ℕ} {T : ℝ} {α : ℝ≥0} (i j : Fin n) (p : Slab n T) :
    idCoeff n α i j p = (1 : Matrix (Fin n) (Fin n) ℝ) i j :=
  HolderSpace.const_apply _ p

theorem idCoeff_quadForm {n : ℕ} {T : ℝ} {α : ℝ≥0} (p : Slab n T) (ξ : Euc n) :
    (Matrix.of fun i j ↦ idCoeff n α i j p).toQuadraticForm' ξ = ‖ξ‖ ^ 2 := by
  have hM : (Matrix.of fun i j ↦ idCoeff n α i j p) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j; simp
  rw [hM, Matrix.toQuadraticForm'_apply]
  simp only [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
  rw [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq]

theorem idCoeff_lower {n : ℕ} {T : ℝ} {α : ℝ≥0} (p : Slab n T) (ξ : Euc n) :
    1 * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ idCoeff n α i j p).toQuadraticForm' ξ := by
  rw [idCoeff_quadForm, one_mul]

theorem idCoeff_isUniformlyParabolic {n : ℕ} {T : ℝ} {α : ℝ≥0} :
    IsUniformlyParabolic (idCoeff n (T := T) α) 1 1 := by
  rw [isUniformlyParabolic_iff]
  exact ⟨zero_lt_one, fun p ξ ↦ ⟨(idCoeff_lower p ξ), by rw [idCoeff_quadForm, one_mul]⟩⟩

theorem norm_idCoeff_le_one {n : ℕ} {T : ℝ} {α : ℝ≥0} (i j : Fin n) :
    ‖idCoeff n (T := T) α i j‖ ≤ 1 := by
  refine (HolderSpace.norm_const_le _).trans ?_
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- Paper linear parabolic operator `ℒ_b φ = φ_t + b · Dφ - Δφ` as a continuous linear map
`X_T →L[ℝ] C^{α, α/2}`. -/
def linOp {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα1 : α ≤ 1)
    (b : Fin n → HolderSpace α (Slab n T) ℝ) :
    XT n hT α →L[ℝ] HolderSpace α (Slab n T) ℝ :=
  euclideanParabolicOperatorL hα1 (idCoeff n α) (fun i ↦ -(b i)) 0

theorem linOp_eq {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα1 : α ≤ 1)
    (b : Fin n → HolderSpace α (Slab n T) ℝ) :
    linOp hα1 b = euclideanParabolicOperatorL (ht := hT) hα1 (idCoeff n α) (fun i ↦ -(b i)) 0 := by
  rw [linOp]

/-- Heat operator `∂_t φ - Δφ`. -/
def heatOp {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα1 : α ≤ 1) :
    XT n hT α →L[ℝ] HolderSpace α (Slab n T) ℝ :=
  linOp hα1 0

theorem heatOp_eq_euclideanParabolicOperatorL {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (hα1 : α ≤ 1) :
    heatOp (n := n) (hT := hT) hα1 =
      euclideanParabolicOperatorL (ht := hT) hα1 (idCoeff n α) 0 0 := by
  rw [heatOp, linOp_eq]
  congr 1
  funext i
  exact neg_zero

@[simp]
theorem linOp_apply {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα1 : α ≤ 1)
    (b : Fin n → HolderSpace α (Slab n T) ℝ) (u : XT n hT α) (p : Slab n T) :
    linOp hα1 b u p =
      timeDerivL u p + (∑ i : Fin n, b i p * gradVec u p i) - laplVal u p := by
  rw [linOp, euclideanParabolicOperatorL_apply]
  have h1 :
      (∑ i : Fin n, ∑ j : Fin n, idCoeff n α i j p *
        spatialSecondFDerivL u p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      laplVal u p := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.one_apply]
  simp only [HolderSpace.zero_apply, zero_mul, add_zero, HolderSpace.neg_apply,
    neg_mul, Finset.sum_neg_distrib, gradVec_apply, h1]
  ring

@[simp]
theorem heatOp_apply {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα1 : α ≤ 1)
    (u : XT n hT α) (p : Slab n T) :
    heatOp hα1 u p = timeDerivL u p - laplVal u p := by
  simp [heatOp]

end Papers.arxiv_2611_15678
