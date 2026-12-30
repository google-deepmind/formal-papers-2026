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

public import Papers.quantum_learning_and_measurement.LearnBridgeSpinSigns

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The three-axis Hamiltonian in the interaction picture
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}

/-- `component` is given by `(-Complex.I) • (pauli k * lift D)`. -/
def component (k : Fin 3) (D : Op E) := (-Complex.I) • (pauli k * lift D)

/-- `raw` is given by `∑ k, component k (M.field k t)`. -/
def raw (M : Bath E a) (t : ℝ) := ∑ k, component k (M.field k t)

theorem component_bound (k : Fin 3) (D : Op E) : ‖component k D‖ ≤ ‖D‖ := by
  rw [component, norm_smul, norm_neg, Complex.norm_I, one_mul]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_pauli k)).trans
    (lift_bound D))

theorem component_skew {D : Op E} (hd : star D = D) (k : Fin 3) :
    star (component k D) = -component k D := by
  rw [component, star_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg, star_mul,
    star_pauli, star_lift, hd, pauli_lift, neg_smul, neg_neg]

omit [CompleteSpace E] in
theorem component_continuous (k : Fin 3) : Continuous (component (E := E) k) := by
  unfold component
  fun_prop

theorem raw_generator (M : Bath E a) : Generator (raw M) (3*a) := by
  constructor
  · exact Finset.stronglyMeasurable_fun_sum (f := fun k t => component k (M.field k t))
      Finset.univ fun k _ => (component_continuous k).comp_stronglyMeasurable (M.bochner k)
  intro t
  calc
    _ ≤ ∑ _ : Fin 3, a := (norm_sum_le Finset.univ (fun k => component k (M.field k t))).trans
        (Finset.sum_le_sum fun k _ =>
      (component_bound k (M.field k t)).trans (M.bound _ _))
    _ = _ := by simp

theorem raw_skew (M : Bath E a) : Skew (raw M) := by
  intro t
  rw [raw, star_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => component_skew (field_star M k t) k

/-- `focus` is given by `f t • component 2 (M.field j t)`. -/
def focus (M : Bath E a) (j : Fin 3) (f : ℝ → ℝ) (t : ℝ) :=
  f t • component 2 (M.field j t)

theorem focus_generator (M : Bath E a) (j : Fin 3) (hf : Envelope f) :
    Generator (focus M j f) (3*a) := by
  constructor
  · exact hf.1.stronglyMeasurable.smul
      ((component_continuous 2).comp_stronglyMeasurable (M.bochner j))
  intro t
  rw [focus, norm_smul, Real.norm_eq_abs]
  have hh := (component_bound 2 (M.field j t)).trans (M.bound _ _)
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf.2 _)).trans
    (hh.trans (by linarith [norm_nonneg (component 2 (M.field j t))]))

theorem focus_skew (M : Bath E a) (j : Fin 3) (f : ℝ → ℝ) :
    Skew (focus M j f) := by
  intro t
  rw [focus, star_smul, star_trivial, component_skew (field_star M j t), smul_neg]


end QuantumLearning.Control.Spin
end

end Papers.quantum_learning_and_measurement
