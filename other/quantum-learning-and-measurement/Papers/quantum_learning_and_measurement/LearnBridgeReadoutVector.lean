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

public import Papers.quantum_learning_and_measurement.LearnBridgeDiagonalExponent

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite-level diagonal controls for prescribed modulations
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
open InnerProductSpace

namespace Readout

variable {G : ℝ} {P Q : Spectrum ι M}
  {α : Type} [Fintype α] [DecidableEq α]

/-- Abbreviation for `EuclideanSpace ℂ α`. -/
abbrev Levels (α : Type) := EuclideanSpace ℂ α

/-- `vector` is given by `WithLp.toLp 2 u`. -/
def vector (u : α → ℂ) : Levels α := WithLp.toLp 2 u

omit [Fintype α] [DecidableEq α] in
theorem coordinate (u : α → ℂ) (i : α) : vector u i = u i := rfl

omit [DecidableEq α] in
theorem vector_norm {u : α → ℂ} (h : ∑ i, ‖u i‖ ^ 2 = 1) :
    ‖vector u‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  exact (congrArg Real.sqrt h).trans Real.sqrt_one

/-- `basis` is given by `EuclideanSpace.single i 1`. -/
def basis (i : α) : Levels α := EuclideanSpace.single i 1

omit [Fintype α] in
theorem basis_apply (i j : α) : basis i j = if j = i then 1 else 0 :=
  PiLp.single_apply _ _ _ _ _

theorem basis_left (i : α) (x : Levels α) : inner ℂ (basis i) x = x i := by
  rw [basis,EuclideanSpace.inner_single_left,map_one,one_mul]

theorem basis_right (i : α) (x : Levels α) : inner ℂ x (basis i) = conj (x i) := by
  rw [← inner_conj_symm,basis_left]

omit [DecidableEq α] in
theorem sum_apply (f : α → Levels α) (j : α) : (∑ i, f i) j = ∑ i, f i j :=
  map_sum (PiLp.proj (𝕜 := ℂ) 2 (fun _ : α => ℂ) j) f univ

theorem expansion (u : α → ℂ) : vector u = ∑ i, u i • basis i := by
  refine PiLp.ext fun j => ?_
  rw [sum_apply,coordinate]
  simp [PiLp.smul_apply,basis_apply]

/-- `diag` is given by `∑ i, (u i : ℂ) • rankOne ℂ (basis i) (basis i)`. -/
def diag (u : α → ℝ) : Operator (Levels α) :=
  ∑ i, (u i : ℂ) • rankOne ℂ (basis i) (basis i)

theorem diag_apply (u : α → ℝ) (x : Levels α) (j : α) :
    diag u x j = (u j : ℂ) * x j := by
  rw [diag,← ContinuousLinearMap.apply_apply,map_sum,sum_apply]
  simp [ContinuousLinearMap.apply_apply,rankOne_apply,basis_left,
    PiLp.smul_apply,basis_apply]

theorem diag_symm (u : α → ℝ) : IsSelfAdjoint (diag u) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change inner ℂ (diag u x) y = inner ℂ x (diag u y)
  simp only [PiLp.inner_apply,RCLike.inner_apply,diag_apply,map_mul,Complex.conj_ofReal]
  exact sum_congr rfl fun i _ => by ring

theorem diag_small (u : α → ℝ) (h : ∀ i, |u i| ≤ 1) : ‖diag u‖ ≤ 1 := by
  refine (diag u).opNorm_le_bound zero_le_one fun x => ?_
  rw [one_mul,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [diag_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (h i)

theorem diag_basis (u : α → ℝ) (i : α) : diag u (basis i) = (u i : ℂ) • basis i := by
  refine PiLp.ext fun j => ?_
  rw [diag_apply,PiLp.smul_apply,basis_apply]
  by_cases h : j = i <;> simp [h]

theorem diag_strong (u : α → ℝ → ℝ) (h : ∀ i, StronglyMeasurable (u i)) :
    StronglyMeasurable (fun t => diag (fun i => u i t)) :=
  Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (show Continuous (fun x : ℝ => (x : ℂ) • rankOne ℂ (basis i) (basis i)) by
        fun_prop).comp_stronglyMeasurable (h i)


end Readout
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
