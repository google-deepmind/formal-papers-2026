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

public import Papers.quantum_learning_and_measurement.GateTetraOutput

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The centered rotations form a regular tetrahedron
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

lemma raw_diag : (∑ i, dI i * dI i) = 3 := by decide +kernel
lemma raw_mixed : ∀ g : Label, (∑ i, dI i * centered i g) = 0 := by decide +kernel
lemma raw_center : ∀ g k : Label, (∑ i, centered i g * centered i k) =
    (if g = k then 3 else -1) * 58496 := by decide +kernel

lemma column_inner (r s t v : ℝ) (g k : Label) :
    ((col r s)ᴴ * col t v) g k =
    ((r*t + s*v * ((if g = k then 3 else -1)*(1-a^2))/3:ℝ):ℂ) := by
  have h0 := congrArg (fun z : ℤ => (z:ℂ)) raw_diag
  have h1 := congrArg (fun z : ℤ => (z:ℂ)) (raw_mixed g)
  have h2 := congrArg (fun z : ℤ => (z:ℂ)) (raw_mixed k)
  have h3 := congrArg (fun z : ℤ => (z:ℂ)) (raw_center g k)
  push_cast at h0 h1 h2 h3
  rw [Matrix.mul_apply]
  calc
    _ = ∑ i : Port, ((r:ℂ)*t/3 * ((dI i:ℂ)*dI i) +
        (s:ℂ)*t/(3*489) * ((dI i:ℂ)*centered i g) +
        (r:ℂ)*v/(3*489) * ((dI i:ℂ)*centered i k) +
        (s:ℂ)*v/(3*489^2) * ((centered i g:ℂ)*centered i k)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [col,conjTranspose_apply,of_apply,Complex.star_def,map_mul,map_add,
        Complex.conj_ofReal,map_div₀,map_intCast,map_ofNat]
      rw [mul_mul_mul_comm,← sq,f_sq_complex]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,h0,h1,h2,h3]
      split <;> norm_num [a] <;> ring

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
