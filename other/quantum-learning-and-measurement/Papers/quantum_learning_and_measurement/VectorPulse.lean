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

public import Papers.quantum_learning_and_measurement.VectorBranch
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact unitary and its coordinate derivatives

The input parameters are a real vector. For each coordinate the ordinary
derivative at the origin produces precisely the two-level action used by
the branch bound. All preparations are held fixed during differentiation.
-/

noncomputable section
namespace Phase.VectorMemory
open scoped InnerProductSpace ComplexConjugate
open NormedSpace

variable {p : ℕ} {W E F : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Abbreviation for `Fin p → ℝ`. -/
abbrev Params (p : ℕ) := Fin p → ℝ

/-- `starGenerator` in exact unitary and its coordinate derivatives. -/
def starGenerator (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] (i : Fin p) :
    Probe p W →L[ℂ] Probe p W := by
  let L : Probe p W →ₗ[ℂ] Probe p W := {
    toFun := kick i
    map_add' := by
      intro x y
      ext j
      cases j with
      | none => simp [kick, add_comm]
      | some r => by_cases hr : r = i <;> simp [kick, hr]
    map_smul' := by
      intro c x
      ext j
      cases j with
      | none => simp [kick]
      | some r => by_cases hr : r = i <;> simp [kick, hr] }
  exact L.mkContinuous 1 fun x => by
    rw [one_mul]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (kick_le i x)

@[simp] lemma starGenerator_apply (i : Fin p) (x : Probe p W) :
    starGenerator W i x = kick i x := rfl

/-- The exponential on bounded operators. -/
def operatorExp (A : E →L[ℂ] E) := exp A

@[simp] lemma operatorExp_zero : operatorExp (0 : E →L[ℂ] E) = 1 := exp_zero

lemma operatorExp_unitary [CompleteSpace E] {A : E →L[ℂ] E}
    (h : A ∈ skewAdjoint (E →L[ℂ] E)) : operatorExp A ∈ unitary (E →L[ℂ] E) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
  exact exp_mem_unitary_of_mem_skewAdjoint h

lemma operatorExp_derivative [CompleteSpace E] (A : E →L[ℂ] E) :
    HasDerivAt (fun t : ℝ => operatorExp (t • A)) A 0 := by
  simpa [operatorExp] using hasDerivAt_exp_smul_const A (0 : ℝ)

/-- Unitary family on the full probe and workspace. -/
def pulse (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] (θ : Params p) :
    Probe p W →L[ℂ] Probe p W := operatorExp (∑ i, θ i • starGenerator W i)

lemma op_zero_smul (A : E →L[ℂ] E) : (0 : ℝ) • A = 0 := zero_smul ℝ A

@[simp] lemma pulse_zero : pulse W (0 : Params p) = 1 := by simp [pulse]

lemma pulse_axis (i : Fin p) (t : ℝ) :
    pulse W (Pi.single i t : Params p) = operatorExp (t • starGenerator W i) := by
  simp [pulse, Pi.single_apply, ite_smul]

variable [CompleteSpace W]

theorem starGenerator_skew (i : Fin p) : starGenerator W i ∈ skewAdjoint (Probe p W →L[ℂ] Probe p
    W) := by
  rw [skewAdjoint.mem_iff, ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, show (-starGenerator W i) x = -starGenerator W i x
      from rfl,
    inner_neg_left,
    starGenerator_apply, starGenerator_apply, kick_inner, ← inner_conj_symm (kick i x) y,
    kick_inner, map_sub, inner_conj_symm, inner_conj_symm, neg_sub]

theorem pulse_unitary (θ : Params p) : pulse W θ ∈ unitary (Probe p W →L[ℂ] Probe p W) := by
  apply operatorExp_unitary
  exact (skewAdjoint _).sum_mem (fun i _ => skewAdjoint.smul_mem _ (starGenerator_skew i))

@[simp] theorem pulse_norm (θ : Params p) (x : Probe p W) : ‖pulse W θ x‖ = ‖x‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (pulse_unitary θ) x

theorem pulse_derivative (i : Fin p) :
    HasDerivAt (fun t : ℝ => pulse W (Pi.single i t : Params p)) (starGenerator W i) 0 := by
  simp_rw [pulse_axis]
  exact operatorExp_derivative _

/-- Composition with a fixed complex-linear map along a real parameter. -/
lemma fixed_map_derivative (A : E →L[ℂ] F) {u : ℝ → E} {v : E} (h : HasDerivAt u v 0) :
    HasDerivAt (fun t => A (u t)) (A v) 0 :=
  (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h

lemma varying_map_derivative {A : ℝ → E →L[ℂ] F} {B : E →L[ℂ] F}
    {u : ℝ → E} {v : E} (hA : HasDerivAt A B 0) (hu : HasDerivAt u v 0) :
    HasDerivAt (fun t => A t (u t)) (B (u 0) + A 0 v) 0 := by
  let L := ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ
  exact (L.hasFDerivAt.comp_hasDerivAt 0 hA).clm_apply hu

theorem call_derivative (V : E →ₗᵢ[ℂ] Probe p W) {X : Params p → E} {y : Fin p → E}
    (i : Fin p) (h : HasDerivAt (fun t => X (Pi.single i t)) (y i) 0) :
    HasDerivAt (fun t : ℝ => pulse W (Pi.single i t : Params p)
      (V (X (Pi.single i t)))) (callTangent V (X 0) y i) 0 := by
  have hh := varying_map_derivative (pulse_derivative (W := W) i)
    (fixed_map_derivative V.toContinuousLinearMap h)
  simpa only [Pi.single_zero, pulse_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
      starGenerator_apply,
    LinearIsometry.coe_toContinuousLinearMap, callTangent, add_comm] using hh

lemma norm_sq_derivative {u : ℝ → E} {v : E} (h : HasDerivAt u v 0) :
    HasDerivAt (fun t => ‖u t‖ ^ 2) (slope (u 0) v) 0 := by
  let _ := InnerProductSpace.rclikeToReal ℂ E
  simpa only [real_inner_eq_re_inner ℂ, RCLike.re_to_complex, slope] using h.norm_sq

end Phase.VectorMemory
end

end Papers.quantum_learning_and_measurement
