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

public import Papers.quantum_learning_and_measurement.StopBridgeCutsTwirl

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}

variable {M P : Mat B}

omit [DecidableEq B] in
theorem positive_pair (hm : M.PosSemidef) (a : Col B) :
    0 ≤ pair a (M*a) := by
  simpa only [pair_sum,Matrix.mul_apply,dotProduct,Matrix.mulVec,Pi.star_apply,
    Complex.star_def] using hm.dotProduct_mulVec_nonneg (fun i => a i ())

omit [DecidableEq B] in
theorem pair_positive (hm : M.IsHermitian) (hp : ∀ a : Col B, 0 ≤ pair a (M*a)) :
    M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hm fun x => ?_
  simpa only [pair_sum,Matrix.mul_apply,Matrix.of_apply,dotProduct,Matrix.mulVec,
    Pi.star_apply,Complex.star_def] using hp (Matrix.of fun i _ => x i)

omit [DecidableEq B] in
theorem pair_le (hm : M ≤ P) (a : Col B) : pair a (M*a) ≤ pair a (P*a) := by
  have hh := positive_pair (Matrix.le_iff.mp hm) a
  rwa [Matrix.sub_mul,pair_sub,sub_nonneg] at hh

omit [DecidableEq B] in
theorem le_of_pair (hm : M.IsHermitian) (hp : P.IsHermitian)
    (h : ∀ a : Col B, pair a (M*a) ≤ pair a (P*a)) : M ≤ P := by
  rw [Matrix.le_iff]
  apply pair_positive (hp.sub hm)
  intro a
  rw [Matrix.sub_mul,pair_sub,sub_nonneg]
  exact h a

theorem project_bound (u : Col B) : project u ≤ (weight u:ℂ) • (1:Mat B) := by
  refine le_of_pair (project_hermitian u) (isHermitian_one.smul
    (show IsSelfAdjoint (weight u:ℂ) from by simp [IsSelfAdjoint])) fun a => ?_
  rw [project_apply,pair_scale,← pair_adj u a,Complex.mul_conj',Matrix.smul_mul,
    Matrix.one_mul,pair_scale,pair_self,← Complex.ofReal_pow,← Complex.ofReal_mul]
  have hh := pow_le_pow_left₀ (norm_nonneg _) (pair_cauchy u a) 2
  rw [mul_pow,sq_sqrt (weight_nonneg _),sq_sqrt (weight_nonneg _)] at hh
  exact_mod_cast hh

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
