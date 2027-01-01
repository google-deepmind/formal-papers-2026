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

public import Papers.quantum_learning_and_measurement.BlockJacobian
public import Papers.quantum_learning_and_measurement.BlockChain

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Statistical derivatives in Hermitian directions

Coordinate paths use Hₐ / √2 to agree with the orthonormal signed-copy
family in the physical likelihood. The gradient bound below uses actual
derivatives of a common law on matrices.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Lower

variable {d κ Ω : Type*} [Fintype d] [DecidableEq d] [Fintype κ] [DecidableEq κ] [Fintype Ω]
  {q : Coordinates d κ} {p : Mat d → Ω → ℝ} {H : Mat d} {e : Experiment κ Ω}

/-- Fields of `AtPoint` for statistical derivatives in Hermitian directions: `base`, `paths`. -/
structure AtPoint (q : Coordinates d κ) (p : Mat d → Ω → ℝ) (H : Mat d)
    (e : Experiment κ Ω) : Prop where
  /-- `AtPoint.base` has type `e.p = p H`. -/
  base : e.p = p H
  /-- `AtPoint.paths` has type `∀ y a z, e.path y a z = p (H + (z / Real.sqrt 2) • q.H a) y`. -/
  paths : ∀ y a z, e.path y a z = p (H + (z / Real.sqrt 2) • q.H a) y

/-- A smooth extension to the ambient matrix space and a Fisher information
bound on the admissible Hermitian subfamily. -/
structure Regular (q : Coordinates d κ) (p : Mat d → Ω → ℝ) (L : ℝ) : Prop where
  /-- `Regular.smooth` has type `∀ y, ContDiff ℝ 1 (fun X => p X y)`. -/
  smooth : ∀ y, ContDiff ℝ 1 (fun X => p X y)
  /-- `Regular.local_info` has type `∀ H, Admissible H → ∃ e, AtPoint q p H e ∧ e.info ≤ L`. -/
  local_info : ∀ H, Admissible H → ∃ e, AtPoint q p H e ∧ e.info ≤ L

/-- `dp` is given by `fderiv ℝ (fun X => p X y) H`. -/
def dp (p : Mat d → Ω → ℝ) (H : Mat d) (y : Ω) : Mat d →L[ℝ] ℝ :=
  fderiv ℝ (fun X => p X y) H

theorem AtPoint.coord (h : AtPoint q p H e) (y : Ω)
    (hs : ContDiff ℝ 1 (fun X => p X y)) (a : κ) :
    dp p H y (q.H a) = Real.sqrt 2 * (e.p y * e.increment y a) := by
  let f : ℝ → Mat d := fun z => H + (z / Real.sqrt 2) • q.H a
  have h₀ : f 0 = H := by simp [f]
  have hf : HasDerivAt f ((1 / Real.sqrt 2) • q.H a) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).div_const _).smul_const _).const_add _)
  have hd : HasFDerivAt (fun X => p X y) (dp p H y) (f 0) := by
    rw [h₀]
    exact (hs.differentiable one_ne_zero H).hasFDerivAt
  have hg := e.gradient y a
  rw [show e.path y a = (fun X => p X y) ∘ f from funext (h.paths y a)] at hg
  have he := (hd.comp_hasDerivAt 0 hf).unique hg
  rw [map_smul, smul_eq_mul] at he
  rw [← he]
  have h₂ : 0 < Real.sqrt 2 := by positivity
  field_simp

theorem AtPoint.arbitrary (h : AtPoint q p H e) (y : Ω)
    (hs : ContDiff ℝ 1 (fun X => p X y)) {V : Mat d} (hv : IsSelfAdjoint V) :
    dp p H y V = e.p y * ∑ i, Real.sqrt 2 * pair (q.H i) V * e.increment y i := by
  conv_lhs => arg 2; rw [← recover_real q hv]
  rw [map_sum, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, h.coord y hs]
  ring

private theorem young (a s c : ℝ) :
    -(a ^ 2 + 2 * c ^ 2 * s ^ 2) ≤ 2 * c * (Real.sqrt 2 * a * s) := by
  have h := sq_nonneg (a + Real.sqrt 2 * c * s)
  have h₂ : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith only [h, congrArg (fun z : ℝ => z * c ^ 2 * s ^ 2) h₂]

theorem AtPoint.young (h : AtPoint q p H e) (y : Ω)
    (hs : ContDiff ℝ 1 (fun X => p X y)) {V : Mat d} (hv : IsSelfAdjoint V) (c : ℝ) :
    -(e.p y * (Lower.hs V + 2 * c ^ 2 * ∑ i, e.increment y i ^ 2)) ≤
      2 * c * dp p H y V := by
  rw [h.arbitrary y hs hv, mul_left_comm (2 * c), ← mul_neg, ← parseval_real q hv,
    Finset.mul_sum, ← sum_add_distrib, ← sum_neg_distrib, Finset.mul_sum univ _ (2 * c)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => Lower.young _ _ _) (e.nonneg y)

theorem AtPoint.mean (h : AtPoint q p H e) (V : Ω → Mat d)
    (hs : ∀ y, ContDiff ℝ 1 (fun X => p X y)) (hv : ∀ y, IsSelfAdjoint (V y))
    {b : ℝ} (hb : ∀ y, Lower.hs (V y) ≤ b) (c : ℝ) :
    -(b + 2 * c ^ 2 * e.info) ≤ 2 * c * ∑ y, dp p H y (V y) := by
  have h₀ := sum_le_sum (s := univ) fun y _ => h.young y (hs y) (hv y) c
  rw [sum_neg_distrib, ← Finset.mul_sum] at h₀
  apply le_trans _ h₀
  rw [neg_le_neg_iff, e.info_eq]
  calc
    _ ≤ ∑ y, e.p y * (b + 2 * c ^ 2 * ∑ i, e.increment y i ^ 2) :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (add_le_add (hb y) le_rfl) (e.nonneg y)
    _ = _ := by
      simp only [mul_add, sum_add_distrib]
      rw [← Finset.sum_mul, e.total, one_mul, Finset.mul_sum]
      exact congrArg (b + ·) (sum_congr rfl fun y _ => mul_left_comm _ _ _)

end Lower


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
