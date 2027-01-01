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

public import Papers.quantum_learning_and_measurement.StopBridgeChain

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω Z : Type} [Fintype Ω] [Fintype Z] {F : E → ℝ}
  {P : Ω → E → ℝ}

/-- `release` is given by `∑ i, P i x * k i z`. -/
def release {E : Type} (P : Ω → E → ℝ) (k : Ω → Z → ℝ) (z : Z) (x : E) :=
  ∑ i, P i x * k i z

theorem LawBound.random {k : Z → ℝ} (hk : ∀ z, 0 ≤ k z) (ht : ∑ z, k z = 1) :
    LawBound (fun z (_ : E) => k z) (fun _ => 0) := by
  have hl : Law (fun z (_ : E) => k z) :=
    ⟨fun _ => ⟨fun z _ => hk z, fun _ => differentiableAt_const _⟩, fun _ => ht⟩
  refine ⟨hl, fun v => ?_⟩
  rw [(hl.smooth v).information]
  have hz (z) : deriv (observe v (fun z (_ : E) => k z) z) 0 = 0 :=
    (hasDerivAt_const 0 (k z)).deriv
  simp only [hz, zero_pow (by decide : 2 ≠ 0),zero_div,sum_const_zero, le_refl]

theorem LawBound.release (hp : LawBound P F) {k : Ω → Z → ℝ}
    (hk : ∀ i z, 0 ≤ k i z) (ht : ∀ i, ∑ z, k i z = 1) :
    LawBound (release P k) F := by
  let R (v : E) (i : Ω) (z : Z) (t : ℝ) := observe v P i t * k i z
  have hs (v : E) (i : Ω) : Smooth (R v i) :=
    ⟨fun z t => mul_nonneg ((hp.smooth v).nonneg i t) (hk i z),
      fun z => ((hp.smooth v).diff i).mul_const (k i z)⟩
  refine ⟨⟨fun v => merge_smooth (hs v), fun x => ?_⟩,fun v => ?_⟩
  · unfold StopBridge.release
    rw [sum_comm]
    simp only [← Finset.mul_sum, ht,mul_one,hp.total]
  · have hh := (hp.chain (fun i => random (hk i) (ht i))).info v
    rw [StopFilter.information, Fintype.sum_sigma, add_zero] at hh
    exact (merge_information (hs v)).trans hh

end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
