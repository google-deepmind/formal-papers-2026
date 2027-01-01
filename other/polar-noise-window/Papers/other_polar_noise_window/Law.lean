/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, A Sharp Noise Window for Polar Filtering (28 December 2026).
https://hexagonmath.org/2612.10473
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Adapted from the author's Apache-2.0 Lean companion at revision
f06f1b53e7cf86419853ef92a98382425479cbe9 in https://github.com/SamPetkov/polar-noise-window.
Changes include module boundaries, imports, namespaces, visibility and documentation.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Papers.other_polar_noise_window.Risk

/-!
# Prediction risk for both noise laws

Sections 2, 3 and 5 use the same spectral risk. The matrix expectations are Bochner
integrals on general probability spaces. Completing the square for each eigenvalue
gives the unconstrained optimum. The last result also treats supplied conditional laws.
-/

namespace Papers.other_polar_noise_window

@[expose] public section

namespace Law
open Matrix MeasureTheory
open Risk (spectralRisk)
noncomputable section

variable {T : ℕ} {lam : Fin T → ℝ} {ν : ℝ}

/-- The optimal gain for a free spectral filter in Section 5. -/
def wienerFilter (ν u : ℝ) : ℝ := 1 / (u + ν)

/-- Attained risk for the unconstrained filter in Section 5. -/
def wienerRisk (lam : Fin T → ℝ) (ν : ℝ) : ℝ :=
  (∑ i, ν / (lam i + ν)) / (T : ℝ)

/-- The squared error separates into the optimal risk and a weighted distance. -/
theorem wiener_decomposition (hl : ∀ i, 0 < lam i) (hν : 0 < ν) (g : ℝ → ℝ) :
    spectralRisk lam ν g = wienerRisk lam ν +
      (∑ i, lam i * (lam i + ν) * (g (lam i) - wienerFilter ν (lam i)) ^ 2) / (T : ℝ) := by
  unfold spectralRisk wienerRisk wienerFilter
  rw [← add_div, ← Finset.sum_add_distrib]
  refine congrArg (fun x : ℝ => x / (T : ℝ)) (Finset.sum_congr rfl ?_)
  intro i _
  have hs : 0 < lam i + ν := add_pos (hl i) hν
  field_simp
  ring

/-- Equality is pointwise on the observed spectrum, including repeated values. -/
theorem wiener_optimal (hT : 0 < T) (hl : ∀ i, 0 < lam i) (hν : 0 < ν) (g : ℝ → ℝ) :
    wienerRisk lam ν ≤ spectralRisk lam ν g ∧
    (spectralRisk lam ν g = wienerRisk lam ν ↔
      ∀ i, g (lam i) = wienerFilter ν (lam i)) := by
  let f (i : Fin T) := lam i * (lam i + ν) * (g (lam i) - wienerFilter ν (lam i)) ^ 2
  have hTr : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hw (i : Fin T) : 0 < lam i * (lam i + ν) := mul_pos (hl i) (add_pos (hl i) hν)
  have hf (i : Fin T) : 0 ≤ f i := mul_nonneg (hw i).le (sq_nonneg _)
  have hd : spectralRisk lam ν g = wienerRisk lam ν + (∑ i, f i) / (T : ℝ) :=
    wiener_decomposition hl hν g
  constructor
  · rw [hd]
    exact le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun i _ => hf i) hTr.le)
  · constructor
    · intro he
      have hz : (∑ i, f i) / (T : ℝ) = 0 := by linarith only [hd, he]
      have hsum : ∑ i, f i = 0 := by
        rw [div_eq_iff hTr.ne', zero_mul] at hz
        exact hz
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hf j)).mp hsum i
        (Finset.mem_univ i)
      unfold f at hi
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left (hw i).ne'))
    · intro he
      have hz : ∑ i, f i = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        unfold f
        rw [he i, sub_self, sq, zero_mul, mul_zero]
      rw [hd, hz, zero_div, add_zero]

theorem wiener_attains (hT : 0 < T) (hl : ∀ i, 0 < lam i) (hν : 0 < ν) :
    spectralRisk lam ν (wienerFilter ν) = wienerRisk lam ν :=
  (wiener_optimal hT hl hν _).2.mpr fun _ => rfl

variable {m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Squared Frobenius norm. -/
def frobSq (A : Matrix (Fin m) (Fin T) ℝ) : ℝ := Matrix.trace (Aᵀ * A)

private lemma frobSq_transpose (A : Matrix (Fin m) (Fin T) ℝ) :
    frobSq Aᵀ = frobSq A := by
  unfold frobSq
  rw [transpose_transpose, trace_mul_comm]

private lemma frobSq_left (P : Matrix (Fin m) (Fin d) ℝ) (A : Matrix (Fin d) (Fin T) ℝ)
    (hP : Pᵀ * P = 1) : frobSq (P * A) = frobSq A := by
  unfold frobSq
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ P A, hP, Matrix.one_mul]

private lemma frobSq_right (A : Matrix (Fin m) (Fin T) ℝ) (Q : Matrix (Fin T) (Fin T) ℝ)
    (hQ : Q * Qᵀ = 1) : frobSq (A * Q) = frobSq A := by
  have he : (Qᵀ)ᵀ * Qᵀ = 1 := by rw [transpose_transpose, hQ]
  rw [← frobSq_transpose (A * Q), transpose_mul, frobSq_left Qᵀ Aᵀ he, frobSq_transpose]

private lemma frobSq_diag (x : Fin T → ℝ) :
    frobSq (diagonal x) = ∑ i, (x i) ^ 2 := by
  unfold frobSq
  rw [diagonal_transpose, diagonal_mul_diagonal, trace_diagonal]
  exact Finset.sum_congr rfl fun i _ => (sq (x i)).symm

private lemma frobSq_add (A B : Matrix (Fin m) (Fin T) ℝ) :
    frobSq (A + B) = frobSq A + trace (Aᵀ * B) + trace (Aᵀ * B) + frobSq B := by
  have he : trace (Bᵀ * A) = trace (Aᵀ * B) := by
    rw [← trace_transpose (Bᵀ * A), transpose_mul, transpose_transpose]
  unfold frobSq
  rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, trace_add,
    trace_add, trace_add, he]
  ring

/-- The right-spectral filter on the input span of V. -/
def rightFilter (P : Matrix (Fin d) (Fin T) ℝ) (lam : Fin T → ℝ) (g : ℝ → ℝ) :=
  P * diagonal (fun i => g (lam i)) * Pᵀ

private lemma rightFilter_symm (P : Matrix (Fin d) (Fin T) ℝ) (lam : Fin T → ℝ)
    (g : ℝ → ℝ) : (rightFilter P lam g)ᵀ = rightFilter P lam g := by
  unfold rightFilter
  rw [transpose_mul, transpose_transpose, transpose_mul, diagonal_transpose, Matrix.mul_assoc]

/-- Deterministic bias and variance, reduced by the thin SVD. -/
theorem svd_risk (U : Matrix (Fin m) (Fin T) ℝ) (V P : Matrix (Fin d) (Fin T) ℝ)
    (Q : Matrix (Fin T) (Fin T) ℝ) (lam : Fin T → ℝ) (ν : ℝ) (g : ℝ → ℝ)
    (hU : Uᵀ * U = 1) (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1)
    (hV : V = P * diagonal (fun i => Real.sqrt (lam i)) * Qᵀ)
    (hl : ∀ i, 0 < lam i) :
    (frobSq (U * Vᵀ * (rightFilter P lam g * V) - U) +
      ν * frobSq (rightFilter P lam g * V)) / (T : ℝ) = spectralRisk lam ν g := by
  let D := diagonal (fun i => Real.sqrt (lam i))
  let h (i : Fin T) := g (lam i) * Real.sqrt (lam i)
  let H := diagonal h
  let C := rightFilter P lam g * V
  have hvq : V * Q = P * D := by
    rw [hV, Matrix.mul_assoc, hQ, Matrix.mul_one]
  have hC : C * Q = P * H := by
    unfold C rightFilter
    rw [Matrix.mul_assoc, hvq, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ P D,
      hP, Matrix.one_mul, Matrix.mul_assoc]
    unfold D H h
    rw [diagonal_mul_diagonal]
  have hvt : Vᵀ * P = Q * D := by
    rw [hV, transpose_mul, transpose_transpose, transpose_mul, diagonal_transpose,
      Matrix.mul_assoc, Matrix.mul_assoc, hP, Matrix.mul_one]
  have hDH : D * H - 1 = diagonal (fun i => lam i * g (lam i) - 1) := by
    unfold D H h
    rw [diagonal_mul_diagonal, ← diagonal_one, diagonal_sub]
    apply congrArg diagonal
    funext i
    calc Real.sqrt (lam i) * (g (lam i) * Real.sqrt (lam i)) - 1
        = Real.sqrt (lam i) ^ 2 * g (lam i) - 1 := by ring
      _ = _ := by rw [Real.sq_sqrt (hl i).le]
  have hB : (U * Vᵀ * C - U) * Q = (U * Q) * diagonal (fun i => lam i * g (lam i) - 1) := by
    rw [Matrix.sub_mul, Matrix.mul_assoc (U * Vᵀ) C Q, hC, ← hDH,
      Matrix.mul_sub, Matrix.mul_one]
    rw [Matrix.mul_assoc U Vᵀ, ← Matrix.mul_assoc Vᵀ P H, hvt]
    simp only [Matrix.mul_assoc]
  have hUQ : (U * Q)ᵀ * (U * Q) = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U Q, hU, Matrix.one_mul, hQ]
  have hb : frobSq (U * Vᵀ * C - U) = ∑ i, (lam i * g (lam i) - 1) ^ 2 := by
    rw [← frobSq_right _ Q hQ', hB, frobSq_left _ _ hUQ, frobSq_diag]
  have hv : frobSq C = ∑ i, lam i * g (lam i) ^ 2 := by
    rw [← frobSq_right C Q hQ', hC, frobSq_left _ _ hP]
    unfold H
    rw [frobSq_diag]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold h
    rw [mul_pow, Real.sq_sqrt (hl i).le, mul_comm]
  change (frobSq (U * Vᵀ * C - U) + ν * frobSq C) / (T : ℝ) = _
  rw [hb, hv]
  unfold spectralRisk
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  simp only [mul_assoc]

/-- A finite real expectation, recorded entry by entry. Integrability rules
out the default value of the Bochner integral for nonintegrable functions. -/
def HasMean (μ : Measure Ω) (A : Ω → Matrix (Fin m) (Fin d) ℝ)
    (M : Matrix (Fin m) (Fin d) ℝ) : Prop :=
  ∀ i j, Integrable (fun ω => A ω i j) μ ∧ (∫ ω, A ω i j ∂μ) = M i j

private lemma trace_pair {μ : Measure Ω} {A : Ω → Matrix (Fin m) (Fin d) ℝ}
    {M : Matrix (Fin m) (Fin d) ℝ} (D : Matrix (Fin d) (Fin m) ℝ)
    (ha : HasMean μ A M) :
    Integrable (fun ω => trace (D * A ω)) μ ∧
    (∫ ω, trace (D * A ω) ∂μ) = trace (D * M) := by
  let f (i : Fin d) (j : Fin m) (ω : Ω) := D i j * A ω j i
  have ht (i : Fin d) (j : Fin m) : Integrable (f i j) μ :=
    (ha j i).1.const_mul (D i j)
  have hr (i : Fin d) : Integrable (fun ω => ∑ j, f i j ω) μ :=
    integrable_finsetSum _ (f := f i) fun j _ => ht i j
  have hsum (i : Fin d) : (∫ ω, ∑ j, f i j ω ∂μ) = ∑ j, D i j * M j i := by
    rw [integral_finsetSum _ (f := f i) (fun j _ => ht i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold f
    rw [integral_const_mul, (ha j i).2]
  let r (i : Fin d) (ω : Ω) := ∑ j, f i j ω
  change Integrable (fun ω => ∑ i, r i ω) μ ∧
    (∫ ω, ∑ i, r i ω ∂μ) = ∑ i, ∑ j, D i j * M j i
  refine ⟨integrable_finsetSum _ (f := r) (fun i _ => hr i), ?_⟩
  rw [integral_finsetSum _ (f := r) (fun i _ => hr i)]
  exact Finset.sum_congr rfl fun i _ => hsum i

private lemma trace_sandwich {μ : Measure Ω} {A : Ω → Matrix (Fin m) (Fin d) ℝ}
    {M : Matrix (Fin m) (Fin d) ℝ} (L : Matrix (Fin T) (Fin m) ℝ)
    (C : Matrix (Fin d) (Fin T) ℝ) (ha : HasMean μ A M) :
    Integrable (fun ω => trace (L * (A ω * C))) μ ∧
    (∫ ω, trace (L * (A ω * C)) ∂μ) = trace (L * (M * C)) := by
  have he (N : Matrix (Fin m) (Fin d) ℝ) :
      trace (L * (N * C)) = trace ((C * L) * N) := by
    rw [← Matrix.mul_assoc L, trace_mul_comm (L * N) C, Matrix.mul_assoc C L N]
  simp only [he]
  exact trace_pair (C * L) ha

private lemma mean_add {μ : Measure Ω} {f g : Ω → ℝ} {a b : ℝ}
    (hf : Integrable f μ ∧ (∫ ω, f ω ∂μ) = a)
    (hg : Integrable g μ ∧ (∫ ω, g ω ∂μ) = b) :
    Integrable (fun ω => f ω + g ω) μ ∧ (∫ ω, f ω + g ω ∂μ) = a + b := by
  exact ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

/-- Both the existence and the value of the quadratic loss integral follow
from the two matrix moments alone. -/
theorem affine_noise (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Ω → Matrix (Fin m) (Fin d) ℝ)
    (B : Matrix (Fin m) (Fin T) ℝ) (C : Matrix (Fin d) (Fin T) ℝ) (ν : ℝ)
    (he : HasMean μ E 0)
    (hc : HasMean μ (fun ω => (E ω)ᵀ * E ω) (ν • (1 : Matrix (Fin d) (Fin d) ℝ))) :
    Integrable (fun ω => frobSq (B + E ω * C)) μ ∧
    (∫ ω, frobSq (B + E ω * C) ∂μ) = frobSq B + ν * frobSq C := by
  have hb : Integrable (fun _ : Ω => frobSq B) μ ∧ (∫ _ : Ω, frobSq B ∂μ) = frobSq B :=
    ⟨integrable_const _, by rw [integral_const, probReal_univ, one_smul]⟩
  have hx := trace_sandwich Bᵀ C he
  rw [Matrix.zero_mul, Matrix.mul_zero, trace_zero] at hx
  have hv := trace_sandwich Cᵀ C hc
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, trace_smul, smul_eq_mul] at hv
  have hq (ω : Ω) : frobSq (E ω * C) = trace (Cᵀ * (((E ω)ᵀ * E ω) * C)) := by
    simp only [frobSq, transpose_mul, Matrix.mul_assoc]
  have h := mean_add (mean_add (mean_add hb hx) hx) hv
  rw [add_zero, add_zero] at h
  simp only [frobSq_add, hq]
  exact h

/-- Expected prediction loss per task under a supplied probability law. -/
def weightRisk (μ : Measure Ω) (E : Ω → Matrix (Fin m) (Fin d) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) (V P : Matrix (Fin d) (Fin T) ℝ)
    (lam : Fin T → ℝ) (g : ℝ → ℝ) : ℝ :=
  (∫ ω, frobSq (((U * Vᵀ + E ω) * rightFilter P lam g) * V - U) ∂μ) / (T : ℝ)

/-- The noisy sum experiment under any probability law with the stated moments. -/
theorem weightRisk_eq_spectralRisk (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Ω → Matrix (Fin m) (Fin d) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) (V P : Matrix (Fin d) (Fin T) ℝ)
    (Q : Matrix (Fin T) (Fin T) ℝ) (lam : Fin T → ℝ) (ν : ℝ)
    (hU : Uᵀ * U = 1) (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1)
    (hV : V = P * diagonal (fun i => Real.sqrt (lam i)) * Qᵀ)
    (hl : ∀ i, 0 < lam i)
    (he : HasMean μ E 0)
    (hc : HasMean μ (fun ω => (E ω)ᵀ * E ω) (ν • (1 : Matrix (Fin d) (Fin d) ℝ))) :
    ∀ g, weightRisk μ E U V P lam g = spectralRisk lam ν g := by
  intro g
  let C := rightFilter P lam g * V
  have hid (ω : Ω) : ((U * Vᵀ + E ω) * rightFilter P lam g) * V - U =
      (U * Vᵀ * C - U) + E ω * C := by
    rw [Matrix.mul_assoc, Matrix.add_mul, add_sub_right_comm]
  unfold weightRisk
  simp only [hid]
  rw [(affine_noise μ E _ C ν he hc).2]
  exact svd_risk U V P Q lam ν g hU hP hQ hQ' hV hl

/-- Per-column second moments imply the aggregate covariance used in the
clean-target experiment, even for dependent perturbations. -/
theorem input_covariance (μ : Measure Ω) (Z : Ω → Matrix (Fin d) (Fin T) ℝ)
    (ν : ℝ) (hT : 0 < T)
    (hcol : ∀ (j : Fin T) (a b : Fin d),
      Integrable (fun ω => Z ω a j * Z ω b j) μ ∧
      (∫ ω, Z ω a j * Z ω b j ∂μ) =
        (ν / (T : ℝ)) * (1 : Matrix (Fin d) (Fin d) ℝ) a b) :
    HasMean μ (fun ω => Z ω * (Z ω)ᵀ) (ν • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  intro a b
  let f (j : Fin T) (ω : Ω) := Z ω a j * Z ω b j
  have hf (j : Fin T) : Integrable (f j) μ := (hcol j a b).1
  refine ⟨integrable_finsetSum Finset.univ (f := f) (fun j _ => hf j), ?_⟩
  change (∫ ω, ∑ j, f j ω ∂μ) = ν * (1 : Matrix (Fin d) (Fin d) ℝ) a b
  rw [integral_finsetSum _ (f := f) (fun j _ => hf j)]
  have he (j : Fin T) : (∫ ω, f j ω ∂μ) =
      (ν / (T : ℝ)) * (1 : Matrix (Fin d) (Fin d) ℝ) a b := (hcol j a b).2
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hTr : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT : (0 : ℝ) < T).ne'
  rw [← mul_assoc, mul_comm (T : ℝ), div_mul_cancel₀ _ hTr]

/-- Expected loss when each input column is perturbed and targets stay fixed. -/
def inputRisk (μ : Measure Ω) (Z : Ω → Matrix (Fin d) (Fin T) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) (V P : Matrix (Fin d) (Fin T) ℝ)
    (lam : Fin T → ℝ) (g : ℝ → ℝ) : ℝ :=
  (∫ ω, frobSq ((U * Vᵀ * rightFilter P lam g) * (V + Z ω) - U) ∂μ) / (T : ℝ)

/-- The clean-target input experiment reduces to the same scalar formula. -/
theorem inputRisk_eq_spectralRisk (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Matrix (Fin d) (Fin T) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) (V P : Matrix (Fin d) (Fin T) ℝ)
    (Q : Matrix (Fin T) (Fin T) ℝ) (lam : Fin T → ℝ) (ν : ℝ)
    (hU : Uᵀ * U = 1) (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1)
    (hV : V = P * diagonal (fun i => Real.sqrt (lam i)) * Qᵀ)
    (hl : ∀ i, 0 < lam i) (hT : 0 < T) (hz : HasMean μ Z 0)
    (hcol : ∀ (j : Fin T) (a b : Fin d),
      Integrable (fun ω => Z ω a j * Z ω b j) μ ∧
      (∫ ω, Z ω a j * Z ω b j ∂μ) =
        (ν / (T : ℝ)) * (1 : Matrix (Fin d) (Fin d) ℝ) a b) :
    ∀ g, inputRisk μ Z U V P lam g = spectralRisk lam ν g := by
  intro g
  let F := rightFilter P lam g
  let W := U * Vᵀ * F
  let B := U * Vᵀ * (F * V) - U
  have hm : HasMean μ (fun ω => (Z ω)ᵀ) 0 := fun i j => hz j i
  have hv : frobSq W = frobSq (F * V) := by
    unfold W
    rw [Matrix.mul_assoc, frobSq_left _ _ hU, ← frobSq_transpose (F * V), transpose_mul]
    unfold F
    rw [rightFilter_symm]
  have he (ω : Ω) : frobSq (W * (V + Z ω) - U) = frobSq (Bᵀ + (Z ω)ᵀ * Wᵀ) := by
    have hb : W * (V + Z ω) - U = B + W * Z ω := by
      rw [Matrix.mul_add, add_sub_right_comm]
      unfold W B
      rw [Matrix.mul_assoc (U * Vᵀ) F V]
    rw [hb, ← frobSq_transpose (B + W * Z ω), transpose_add, transpose_mul]
  have hc : HasMean μ (fun ω => ((Z ω)ᵀ)ᵀ * (Z ω)ᵀ)
      (ν • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    simpa only [transpose_transpose] using input_covariance μ Z ν hT hcol
  change (∫ ω, frobSq (W * (V + Z ω) - U) ∂μ) / (T : ℝ) = _
  simp only [he]
  rw [(affine_noise μ (fun ω => (Z ω)ᵀ) Bᵀ Wᵀ ν hm hc).2,
    frobSq_transpose, frobSq_transpose, hv]
  exact svd_risk U V P Q lam ν g hU hP hQ hQ' hV hl

/-- For almost every design, the risk computed under the supplied conditional
noise law equals the spectral formula for *all* gains simultaneously. In
particular, gains may be chosen after observing the design. The Wiener filter
minimizes this conditional loss uniquely on the realized spectrum. -/
theorem conditional_weightRisk_wiener {Θ : Type*} [MeasurableSpace Θ]
    (ρ : Measure Θ) (κ : Θ → Measure Ω) (E : Θ → Ω → Matrix (Fin m) (Fin d) ℝ)
    (U : Θ → Matrix (Fin m) (Fin T) ℝ) (V P : Θ → Matrix (Fin d) (Fin T) ℝ)
    (Q : Θ → Matrix (Fin T) (Fin T) ℝ) (lam : Θ → Fin T → ℝ)
    (hT : 0 < T) (hν : 0 < ν)
    (hdesign : ∀ᵐ θ ∂ρ, (U θ)ᵀ * U θ = 1 ∧ (P θ)ᵀ * P θ = 1 ∧
      (Q θ)ᵀ * Q θ = 1 ∧ Q θ * (Q θ)ᵀ = 1 ∧
      V θ = P θ * diagonal (fun i => Real.sqrt (lam θ i)) * (Q θ)ᵀ ∧
      ∀ i, 0 < lam θ i)
    (hlaw : ∀ᵐ θ ∂ρ, IsProbabilityMeasure (κ θ) ∧ HasMean (κ θ) (E θ) 0 ∧
      HasMean (κ θ) (fun ω => (E θ ω)ᵀ * E θ ω)
        (ν • (1 : Matrix (Fin d) (Fin d) ℝ))) :
    ∀ᵐ θ ∂ρ, ∀ g : ℝ → ℝ,
      weightRisk (κ θ) (E θ) (U θ) (V θ) (P θ) (lam θ) g = spectralRisk (lam θ) ν g ∧
      weightRisk (κ θ) (E θ) (U θ) (V θ) (P θ) (lam θ) (wienerFilter ν) ≤
        weightRisk (κ θ) (E θ) (U θ) (V θ) (P θ) (lam θ) g ∧
      (weightRisk (κ θ) (E θ) (U θ) (V θ) (P θ) (lam θ) g = wienerRisk (lam θ) ν ↔
        ∀ i, g (lam θ i) = wienerFilter ν (lam θ i)) := by
  apply (hdesign.and hlaw).mono
  intro θ h
  obtain ⟨⟨hU, hP, hQ, hQ', hV, hl⟩, hμ, he, hc⟩ := h
  let _ : IsProbabilityMeasure (κ θ) := hμ
  have hw := weightRisk_eq_spectralRisk (κ θ) (E θ) (U θ) (V θ) (P θ) (Q θ)
    (lam θ) ν hU hP hQ hQ' hV hl he hc
  intro g
  refine ⟨hw g, ?_⟩
  rw [hw (wienerFilter ν), hw g, wiener_attains hT hl hν]
  exact wiener_optimal hT hl hν g

end
end Law

end

end Papers.other_polar_noise_window
