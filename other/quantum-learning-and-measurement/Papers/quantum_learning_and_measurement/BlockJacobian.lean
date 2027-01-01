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

public import Papers.quantum_learning_and_measurement.BlockChart

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Divergence of the bounded chart

The diagonal sum has a closed formula even when the Hermitian input and
its variations do not commute.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Lower

variable {d κ : Type*} [Fintype d] [DecidableEq d] [Fintype κ] [DecidableEq κ]


/-- Scalar partial derivative in coordinate i. -/
def part (f : (κ → ℝ) → ℝ) (x : κ → ℝ) (i : κ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Divergence, with scalar components as a family of functions. -/
def divergence (f : κ → (κ → ℝ) → ℝ) (x : κ → ℝ) : ℝ :=
  ∑ i, part (f i) x i

variable (q : Coordinates d κ) (β : ℝ)

include q in
theorem card_real : (Fintype.card κ : ℝ) = (Fintype.card d : ℝ) ^ 2 := by
  exact_mod_cast q.size

theorem recover_real {V : Mat d} (hv : IsSelfAdjoint V) :
    ∑ i, pair (q.H i) V • q.H i = V := by
  refine Eq.trans ?_ (q.resolution V)
  exact sum_congr rfl fun i _ => by rw [pair, ← Complex.coe_smul, trace_real (q.self i) hv]

theorem parseval_real {V : Mat d} (hv : IsSelfAdjoint V) :
    ∑ i, pair (q.H i) V ^ 2 = hs V := by
  rw [hs_self hv]
  exact q.parseval hv

theorem assemble_single (i : κ) : assemble q (Pi.single i 1) = q.H i := by
  simp [assemble, Pi.single_apply, ite_smul]

/-- `value` is given by `pair (q.H i) (model q β x)`. -/
def value (i : κ) (x : κ → ℝ) := pair (q.H i) (model q β x)

theorem value_smooth (i : κ) : ContDiff ℝ 1 (value q β i) :=
  (pairL (q.H i)).contDiff.comp (model_smooth q β)

theorem diag_eq (x : κ → ℝ) (i : κ) :
    part (value q β i) x i =
      β * pair (q.H i) (res (assemble q x) * q.H i * res (assemble q x)) := by
  have h := ((pairL (q.H i)).hasFDerivAt.comp x
    (((model_smooth q β).differentiable one_ne_zero) x).hasFDerivAt).fderiv
  unfold part
  rw [show fderiv ℝ (value q β i) x = _ from h, ContinuousLinearMap.comp_apply,
    model_deriv, assemble_single, map_smul, smul_eq_mul]
  exact congrArg (β * ·) (pair_herm (q.self i) _)

theorem diag_upper {β : ℝ} (hb : 0 ≤ β) (x : κ → ℝ) (i : κ) :
    part (value q β i) x i ≤ β := by
  have h := res_norm (assemble_self q x)
  rw [diag_eq]
  apply mul_le_of_le_one_right hb
  have h₀ := pair_sq (q.self i) (res (assemble q x) * q.H i * res (assemble q x))
  rw [unit_hs q, one_mul] at h₀
  have h₁ := h₀.trans ((hs_right h _).trans (hs_left h _))
  rw [unit_hs q] at h₁
  nlinarith only [h₁]

theorem divergence_eq (x : κ → ℝ) :
    divergence (value q β) x = β * (Matrix.trace (res (assemble q x)) ^ 2).re := by
  rw [← trace_sandwich_sum q, Complex.re_sum, Finset.mul_sum]
  exact sum_congr rfl fun i _ => diag_eq q β x i

theorem divergence_lower {β : ℝ} (hb : 0 ≤ β) (x : κ → ℝ)
    (hx : ∑ i, x i ^ 2 ≤ (Fintype.card d : ℝ) / 256) :
    7 / 8 * β * Fintype.card κ ≤ divergence (value q β) x := by
  rw [divergence_eq, card_real q]
  have h := trace_res_lower (assemble_self q x) (by rwa [hs_assemble])
  linarith only [mul_le_mul_of_nonneg_left h hb]

end Lower


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
