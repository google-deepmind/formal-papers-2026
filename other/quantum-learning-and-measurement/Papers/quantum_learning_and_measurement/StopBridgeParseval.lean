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

public import Papers.quantum_learning_and_measurement.StopBridgeConfidence
public import Mathlib.Analysis.Polynomial.Fourier

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

namespace Short

/-- `series` is given by `∑ j ∈ range n, c j * z^j`. -/
def series (n : ℕ) (c : ℕ → ℂ) (z : ℂ) := ∑ j ∈ range n, c j * z^j

/-- `polynomial` is given by `∑ j ∈ range n, Polynomial.C (c j) * Polynomial.X ^ j`. -/
def polynomial (n : ℕ) (c : ℕ → ℂ) : Polynomial ℂ :=
  ∑ j ∈ range n, Polynomial.C (c j) * Polynomial.X ^ j

theorem evaluate (n : ℕ) (c : ℕ → ℂ) (z : ℂ) :
    Polynomial.eval z (polynomial n c) = series n c z := by
  simp [polynomial,series,Polynomial.eval_finsetSum]

theorem coefficient (n : ℕ) (c : ℕ → ℂ) (i : ℕ) :
    (polynomial n c).coeff i = if i<n then c i else 0 := by
  simp [polynomial]

theorem support_subset (n : ℕ) (c : ℕ → ℂ) :
    (polynomial n c).support ⊆ range n := by
  intro i hi
  rw [Polynomial.mem_support_iff,coefficient] at hi
  rw [mem_range]
  exact of_not_not fun hn => hi (ite_eq_right hn)

theorem parseval (n : ℕ) (c : ℕ → ℂ) :
    circleAverage (fun z => ‖series n c z‖^2) 0 1 = ∑ j ∈ range n, ‖c j‖^2 := by
  have hh := (polynomial n c).sum_sq_norm_coeff_eq_circleAverage
  simp only [evaluate] at hh
  rw [← hh,sum_subset (support_subset n c) ?_]
  · exact sum_congr rfl fun i hi => by rw [coefficient,ite_eq_left (mem_range.mp hi)]
  intro i _ hi
  rw [Polynomial.mem_support_iff,not_not] at hi
  simp [hi]

theorem evaluate_bound (n : ℕ) (c : ℕ → ℂ) (hz : ‖z‖ = 1) :
    ‖series n c z‖^2 ≤ n * circleAverage (fun z => ‖series n c z‖^2) 0 1 := by
  rw [parseval]
  have hh := norm_sum_le (range n) (fun i => c i * z^i)
  simp only [norm_mul,norm_pow,hz,one_pow,mul_one] at hh
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  simpa only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ)) (fun j => ‖c j‖)

end Short
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
