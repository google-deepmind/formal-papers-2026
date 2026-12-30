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

public import Papers.quantum_learning_and_measurement.WordFamilyTen

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Replacing the exponential by any function of a frequency difference
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

variable {ι : Type}

/-- `wave` is given by `Complex.exp (Complex.I * (x:ℂ) * (t:ℂ))`. -/
def wave (x t : ℝ) := Complex.exp (Complex.I * (x:ℂ) * (t:ℂ))

lemma wave_zero (x : ℝ) : wave x 0 = 1 := by simp [wave]
lemma wave_origin (t : ℝ) : wave 0 t = 1 := by simp [wave]

lemma wave_deriv (x t : ℝ) :
    HasDerivAt (wave x) (Complex.I * (x:ℂ) * wave x t) t := by
  have h := (Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul (Complex.I * x)
  unfold wave
  simpa [mul_comm] using h.cexp

lemma modulate {s : Finset ι} {x : ι → ℝ} {c : ι → ℂ}
    (h : ∀ t, ∑ i ∈ s, c i * wave (x i) t = 0) (a t : ℝ) :
    ∑ i ∈ s, ((x i:ℂ)-a) * c i * wave (x i) t = 0 := by
  have hd := HasDerivAt.fun_sum (u:=s)
    (fun i _ => (wave_deriv (x i) t).const_mul (c i))
  simp_rw [h] at hd
  have he := hd.unique (hasDerivAt_const t (0:ℂ))
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [mul_zero]
  calc
    _ = (∑ i ∈ s, c i * (Complex.I * x i * wave (x i) t)) -
        Complex.I * a * ∑ i ∈ s, c i * wave (x i) t := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [h,he,mul_zero,sub_zero]

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
