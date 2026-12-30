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

public import Papers.quantum_learning_and_measurement.BlockScores
public import Papers.quantum_learning_and_measurement.BlockInfluence

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The clipped mean error field

Differentiate the estimator's mean clipped error. The first term records
the Jacobian on successful coordinates. The second contains derivatives
of the probability law.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Lower

variable {d κ Ω : Type*} [Fintype d] [DecidableEq d] [Fintype κ] [DecidableEq κ] [Fintype Ω]
  (q : Coordinates d κ) (p : Mat d → Ω → ℝ) (t : Ω → κ → ℝ) (β τ : ℝ)

/-- `weight` is given by `p (model q β x) y`. -/
def weight (y : Ω) (x : κ → ℝ) := p (model q β x) y

/-- `residual` is given by `value q β i x - t y i`. -/
def residual (x : κ → ℝ) (y : Ω) (i : κ) := value q β i x - t y i

/-- `u` is given by `clip τ (residual q t β x y i)`. -/
def u (x : κ → ℝ) (y : Ω) (i : κ) := clip τ (residual q t β x y i)

/-- `bias` is given by `∑ y, weight q p β y x * u q t β τ x y i`. -/
def bias (i : κ) (x : κ → ℝ) := ∑ y, weight q p β y x * u q t β τ x y i

/-- `mainTerm` is given by `∑ y, weight q p β y x * ∑ i, slope τ (residual q t β x y i) * part
(value q β i) x i`. -/
def mainTerm (x : κ → ℝ) :=
  ∑ y, weight q p β y x * ∑ i, slope τ (residual q t β x y i) * part (value q β i) x i

/-- `scoreTerm` is given by `∑ y, dp p (model q β x) y (fderiv ℝ (model q β) x (u q t β τ x y))`.
-/
def scoreTerm (x : κ → ℝ) :=
  ∑ y, dp p (model q β x) y (fderiv ℝ (model q β) x (u q t β τ x y))

omit [Fintype Ω] in
theorem weight_smooth (hp : ∀ y, ContDiff ℝ 1 (fun X => p X y)) (y : Ω) :
    ContDiff ℝ 1 (weight q p β y) :=
  (hp y).comp (model_smooth q β)

omit [Fintype Ω] in
theorem u_smooth (y : Ω) (i : κ) : ContDiff ℝ 1 (fun x => u q t β τ x y i) :=
  (clip_smooth τ).comp ((value_smooth q β i).sub contDiff_const)

theorem bias_smooth (hp : ∀ y, ContDiff ℝ 1 (fun X => p X y)) (i : κ) :
    ContDiff ℝ 1 (bias q p t β τ i) :=
  ContDiff.sum fun y _ => (weight_smooth q p β hp y).mul (u_smooth q t β τ y i)

theorem bias_bound {τ : ℝ} (ht : 0 ≤ τ) {L : ℝ}
    (h : Regular q p L) (hb : 0 ≤ β) (hβ : β ≤ 1 / 2) (i : κ) (x : κ → ℝ) :
    |bias q p t β τ i x| ≤ 2 * τ := by
  obtain ⟨e, he, _⟩ := h.local_info (model q β x)
    (chart_admissible (assemble_self q x) hb hβ)
  unfold bias weight
  rw [← he.base]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ y, e.p y * (2 * τ) := sum_le_sum fun y _ => by
      rw [abs_mul, abs_of_nonneg (e.nonneg y)]
      exact mul_le_mul_of_nonneg_left (clip_bound ht _) (e.nonneg _)
    _ = _ := by rw [← Finset.sum_mul, e.total, one_mul]

omit [Fintype Ω] in
theorem part_u {τ : ℝ} (ht : 0 < τ) (x : κ → ℝ) (y : Ω) (i : κ) :
    part (fun z => u q t β τ z y i) x i =
      slope τ (residual q t β x y i) * part (value q β i) x i := by
  have hv := (((value_smooth q β i).differentiable one_ne_zero x).hasFDerivAt.sub_const (t y i))
  have hu := ((clip_deriv ht _).comp_hasFDerivAt x hv).fderiv
  unfold part
  rw [show fderiv ℝ (fun z => u q t β τ z y i) x = _ from hu]
  rfl

private theorem part_bias {τ : ℝ} (ht : 0 < τ)
    (hp : ∀ y, ContDiff ℝ 1 (fun X => p X y)) (x : κ → ℝ) (i : κ) :
    part (bias q p t β τ i) x i =
      ∑ y, (weight q p β y x *
        (slope τ (residual q t β x y i) * part (value q β i) x i) +
        u q t β τ x y i * part (weight q p β y) x i) := by
  let f := fun y z => weight q p β y z * u q t β τ z y i
  have hw y := (weight_smooth q p β hp y).differentiable one_ne_zero x
  have hu y := (u_smooth q t β τ y i).differentiable one_ne_zero x
  have hs := fderiv_fun_sum (u := univ) (A := f) (fun y _ => (hw y).mul (hu y))
  rw [part]
  rw [show fderiv ℝ (bias q p t β τ i) x = _ from hs]
  let E := ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1 : κ → ℝ)
  change E _ = _
  rw [map_sum]
  refine sum_congr rfl fun y _ => ?_
  unfold f
  rw [fderiv_fun_mul (hw y) (hu y), ← part_u q t β ht x y i]
  rfl

omit [Fintype Ω] in
private theorem weight_score (hp : ∀ y, ContDiff ℝ 1 (fun X => p X y))
    (x : κ → ℝ) (y : Ω) (v : κ → ℝ) :
    ∑ i, v i * part (weight q p β y) x i =
      dp p (model q β x) y (fderiv ℝ (model q β) x v) := by
  have h := fderiv_comp x (f := model q β)
    ((hp y).differentiable one_ne_zero _) ((model_smooth q β).differentiable one_ne_zero x)
  have hv : ∑ i, v i • (Pi.single i 1 : κ → ℝ) = v := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = fderiv ℝ (weight q p β y) x (∑ i, v i • (Pi.single i 1 : κ → ℝ)) := by
      simp only [part, map_sum, map_smul, smul_eq_mul]
    _ = _ := by
      rw [hv, show fderiv ℝ (weight q p β y) x = _ from h]
      rfl

theorem bias_divergence {τ : ℝ} (ht : 0 < τ)
    (hp : ∀ y, ContDiff ℝ 1 (fun X => p X y)) (x : κ → ℝ) :
    divergence (bias q p t β τ) x = mainTerm q p t β τ x + scoreTerm q p t β τ x := by
  unfold divergence mainTerm scoreTerm
  simp_rw [part_bias q p t β ht hp]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_add_distrib, ← Finset.mul_sum, weight_score q p β hp]

end Lower


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
