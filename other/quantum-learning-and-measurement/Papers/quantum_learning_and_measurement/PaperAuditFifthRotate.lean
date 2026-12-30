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

public import Papers.quantum_learning_and_measurement.PaperAuditFifthAdjustment

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Local phase alignment at each site
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Papers.quantum_learning_and_measurement.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


variable {n : Type} [Fintype n] [DecidableEq n] {V : Submodule ℝ (Mat n)}
    {X Y F W : Mat n} {p : ℝ} {e : ℂ}

/-- `weight` is given by `(p : ℂ) * center X Y W + e * (2 * half X Y W)`. -/
def weight (p : ℝ) (e : ℂ) (X Y W : Mat n) : ℂ :=
  (p : ℂ) * center X Y W + e * (2 * half X Y W)

omit [DecidableEq n] in
theorem weight_rotate (r : ℂ) :
    weight p e X Y (r • W) = r * weight p e X Y W := by
  simp only [weight, center, half, Matrix.mul_smul, trace_smul, smul_eq_mul]
  ring

theorem baseline (hx : proc V X) (hy : proc V Y) (hf : tester V F) :
    center X Y F = 1 ∧ half X Y F = 0 := by
  rw [center, half, hf.2 _ (hx.mid hy), Matrix.sub_mul, trace_sub, hf.2 _ hy, hf.2 _ hx]
  simp

/-- A row can be phase rotated or replaced by the reference tester. The real
objective for the common direction can only increase. -/
theorem adjust (hx : proc V X) (hy : proc V Y) (hf : tester V F)
    (hw : cross V W) (hp : 0 < p) (he : ‖e‖ = 1) :
    ∃ Z, cross V Z ∧ Adjusted p (center X Y Z) (half X Y Z) ∧
      (weight p e X Y W).re ≤ (weight p e X Y Z).re := by
  let z := weight p e X Y W
  rcases le_total p ‖z‖ with h | h
  · obtain ⟨r, hr, ha⟩ := _root_.Papers.quantum_learning_and_measurement.Phase.align z
    have ht : weight p e X Y (r • W) = (‖z‖ : ℂ) := by
      rw [weight_rotate]
      exact ha
    refine ⟨r • W, hw.rotate hr, ?_, ?_⟩
    · exact adjusted_of_real hp (pair_of_cross hx hy (hw.rotate hr)).center he h ht
    · rw [ht, Complex.ofReal_re]
      exact Complex.re_le_norm z
  · obtain ⟨hc,hd⟩ := baseline hx hy hf
    refine ⟨F, hf.cross_self, ?_, ?_⟩
    · simp [Adjusted, hc, hd]
    · rw [show weight p e X Y F = p by simp [weight,hc,hd],Complex.ofReal_re]
      exact (Complex.re_le_norm z).trans h

end QuantumLearning.Fifth
end

end Papers.quantum_learning_and_measurement
