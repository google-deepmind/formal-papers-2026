/-
Copyright (c) 2026 the Omega Institute and Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.MeasurementGram
public import Papers.arxiv_2611_30220.PinchingRigidity

/-!
# Pure signals in the equality case

Adapted from the author's Lean companion to arXiv:2611.30220v1 and the Omega Institute's
Apache-2.0 subentropy library.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Measurement

open Matrix Representations Pinching Quadratic
open scoped BigOperators MatrixOrder ComplexOrder

variable {X B Y : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] [Fintype Y]

omit [DecidableEq X] [DecidableEq B] in
theorem common_pure_of_gram (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (ρ : X → Matrix B B ℂ)
    (hρ : ∀ x, (ρ x).PosSemidef ∧ (ρ x).trace = 1) (v : X × B → ℂ) (hv : amplitude v v = 1)
    (hG : (rowRoot (fun x ↦ p x • ρ x)).conjTranspose * rowRoot (fun x ↦ p x • ρ x) =
      projector v) :
    ∃ u : B → ℂ, amplitude u u = 1 ∧ ∀ x, 0 < p x → ρ x = projector u := by
  classical
  let M := rowRoot (fun x ↦ p x • ρ x)
  let V : Matrix (X × B) Unit ℂ := fun i _ ↦ v i
  let U := M * V
  let u (b : B) := U b ()
  have hV : V.conjTranspose * V = 1 := by
    ext i j
    calc
      (V.conjTranspose * V) i j = amplitude v v := rfl
      _ = (1 : Matrix Unit Unit ℂ) i j := by simpa using hv
  have hVV : V * V.conjTranspose = projector v := by
    ext i j
    calc
      (V * V.conjTranspose) i j = ∑ _ : Unit, v i * star (v j) := rfl
      _ = (projector v) i j := by simp [projector, vecMulVec]
  have hMV : M.conjTranspose * M = V * V.conjTranspose := hG.trans hVV.symm
  have hU : U.conjTranspose * U = 1 := by
    calc
      _ = V.conjTranspose * (M.conjTranspose * M) * V := by
        simp only [U, conjTranspose_mul, Matrix.mul_assoc]
      _ = (V.conjTranspose * V) * (V.conjTranspose * V) := by
        rw [hMV]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV, mul_one]
  have hu : ∑ b, star (u b) * u b = 1 := congrArg (fun A : Matrix Unit Unit ℂ ↦ A () ()) hU
  have horth : (V * V.conjTranspose) * (1 - V * V.conjTranspose) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    have hid : V * V.conjTranspose * (V * V.conjTranspose) = V * V.conjTranspose := by
      calc
        _ = V * (V.conjTranspose * V) * V.conjTranspose := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hV, Matrix.mul_one]
    rw [hid, sub_self]
  have hzero : M * (1 - V * V.conjTranspose) = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    calc
      _ = (1 - V * V.conjTranspose).conjTranspose * ((M.conjTranspose * M) *
          (1 - V * V.conjTranspose)) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hMV, horth, Matrix.mul_zero]
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hzero
  have hfac : M = U * V.conjTranspose := hzero.trans (Matrix.mul_assoc _ _ _).symm
  have htrace : (U * U.conjTranspose).trace = 1 := by
    rw [Matrix.trace_mul_comm, hU]
    simp
  refine ⟨u, hu, ?_⟩
  intro x hx
  let K := V.conjTranspose * blockProjector (B := B) x * V
  let c := K () ()
  have hK : K = c • (1 : Matrix Unit Unit ℂ) := by
    ext i j
    cases i; cases j; simp [c]
  have hsignal : p x • ρ x = c • (U * U.conjTranspose) := by
    calc
      _ = M * blockProjector x * M.conjTranspose :=
        (row_block_contraction _ (fun i ↦ (hρ i).1.smul (hp i)) x).symm
      _ = U * K * U.conjTranspose := by
        conv_lhs => rw [hfac]
        simp only [K, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = _ := by rw [hK, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hc := congrArg Matrix.trace hsignal
  simp only [Matrix.trace_smul, (hρ x).2,
    htrace, Complex.real_smul, smul_eq_mul, mul_one] at hc
  apply Matrix.ext
  intro a b
  have hentry := congrArg (fun A : Matrix B B ℂ ↦ A a b) hsignal
  rw [← hc] at hentry
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_unique] at hentry
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hx.ne') hentry

/-- Place a copy of a normalized signal vector in each label block. -/
@[expose] def recordIsometry (v : B → ℂ) : Matrix (X × B) X ℂ :=
  fun i x ↦ if i.1 = x then v i.2 else 0

omit [DecidableEq B] in
theorem recordIsometry_isometry (v : B → ℂ) (hv : ∑ b, star (v b) * v b = 1) :
    (recordIsometry (X := X) v).conjTranspose * recordIsometry (X := X) v = 1 := by
  ext x z
  by_cases hxz : x = z
  · subst z
    simpa [recordIsometry, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, eq_comm] using hv
  · simp [recordIsometry, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, hxz, eq_comm]


theorem conditional_identical (p : X → ℝ) (hs : ∑ x, p x = 1) (u : B → ℂ)
    (hu : amplitude u u = 1) :
    conditionalQ (fun x ↦ p x • projector u) = classicalSubentropy p := by
  let J := recordIsometry (X := X) u
  have hJ : jointState (fun x ↦ p x • projector u) =
      J * diagonal (fun x ↦ (p x : ℂ)) * J.conjTranspose := by
    ext ⟨x,i⟩ ⟨y,j⟩
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, J,
      recordIsometry, jointState, Matrix.smul_apply, Complex.real_smul, projector,
      Matrix.vecMulVec_apply, Pi.star_apply]
    by_cases h : x = y
    · subst y
      simp only [↓reduceIte, RCLike.star_def, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ]
      ring
    · simp [h, eq_comm]
  have hpure : matrixSubentropy (projector u) = 0 := matrixSubentropy_pure _ hu
  rw [conditionalQ, hJ, ← Finset.sum_smul, hs, one_smul, hpure, sub_zero,
    matrixSubentropy_isometric_embedding _ _ (recordIsometry_isometry u hu)]
  rfl

theorem identical_saturates (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (u : B → ℂ) (hu : amplitude u u = 1) (F : Y → Matrix B B ℂ)
    (hF : QuantumCounterexample.IsPOVM F) :
    conditionalQ (fun x ↦ p x • projector u) = posteriorAverage (fun x ↦ p x • projector u) F := by
  classical
  let A x := p x • projector u
  have hA x : (A x).PosSemidef := (Matrix.posSemidef_vecMulVec_self_star _).smul (hp x)
  have hsum : ∑ x, A x = projector u := by
    simp only [A, ← Finset.sum_smul, hs, one_smul]
  have hout y : outcome A (F y) = (F y * projector u).trace.re := by rw [outcome, hsum]
  have hq y : 0 ≤ outcome A (F y) := by
    rw [← mass_effect A hA]
    exact mass_nonneg _ ((hF.1 y).conjTranspose_mul_mul_same _)
  have hpost y (hy : 0 < outcome A (F y)) : posterior A (F y) = p := by
    funext x
    have hweight : (F y * A x).trace.re = p x * (F y * projector u).trace.re := by
      simp only [A, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    rw [posterior, hout, hweight, mul_div_cancel_right₀ _ ((hout y) ▸ hy.ne')]
  have ht : (projector u).trace = 1 := by
    simpa only [projector, Matrix.trace_vecMulVec, amplitude, dotProduct_comm] using hu
  have htotal : ∑ y, outcome A (F y) = 1 := by
    simp only [hout, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hF.2,
      Matrix.one_mul, ht, Complex.one_re]
  suffices h : classicalSubentropy p = posteriorAverage A F from
    (conditional_identical p hs u hu).trans h
  rw [posteriorAverage, Finset.sum_filter]
  calc
    _ = (∑ y, outcome A (F y)) * classicalSubentropy p := by rw [htotal, one_mul]
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : 0 < outcome A (F y)
      · simp [hy, hpost y hy]
      · simp [le_antisymm (le_of_not_gt hy) (hq y)]

end Papers.arxiv_2611_30220.Measurement
