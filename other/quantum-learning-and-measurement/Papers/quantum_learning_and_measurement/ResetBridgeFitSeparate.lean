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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitMoments

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}
variable {q q' : Report n}

theorem separating (hv : traceless V) (hd : D.IsHermitian)
    (h : ∀ H : Bool → Mat n, (∀ i, (H i).PosSemidef) → tester V (∑ i, H i) →
        rp D (H true) - rp D (H false) = 0) : D = 0 := by
  obtain ⟨a, _, Y, ⟨F, hf, h₁, h₂⟩, he⟩ := residual_absorbs hv (by norm_num : (0:ℝ) < 1) D hd
  rw [one_smul] at h₁ h₂
  let H := fun i : Bool => if i then (1/2:ℝ) • (F + Y) else (1/2:ℝ) • (F - Y)
  have hp (i) : (H i).PosSemidef := by
    cases i
    · exact h₂.smul (by norm_num : (0:ℝ) ≤ 1/2)
    · exact h₁.smul (by norm_num : (0:ℝ) ≤ 1/2)
  have ht : (∑ i, H i) = F := by
    simp only [Fintype.sum_bool, H, ↓reduceIte, Bool.false_eq_true]
    module
  have hh := h H hp (ht.symm ▸ hf)
  simp only [H, ↓reduceIte, Bool.false_eq_true, rp_smul, rp_add, rp_sub] at hh
  have hz : rp D Y = 0 := by linarith
  have hz' : rp D D = 0 := by
    calc rp D D = rp D (a • Y) := by rw [he]
         _ = 0 := by rw [rp_smul,hz,mul_zero]
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  apply trace_re_zero (posSemidef_conjTranspose_mul_self D)
  rw [hd.eq]
  exact hz'

theorem report_separating (hv : traceless V) (hd : D.IsHermitian)
    (h : ∀ q ∈ reports V, mean q D = 0) : D = 0 := by
  apply separating hv hd
  intro H hp ht
  let f := fun i : Bool => if i then (1:ℝ) else -1
  have hh := h _ (bundle_mem (f := f) hv hp ht (by intro i; cases i <;> norm_num [f]))
  rw [bundle_mean, Fintype.sum_bool, rp_comm D, rp_comm D] at *
  simpa [f,sub_eq_add_neg] using hh

theorem cross_separating (hv : traceless V) (hd : D.IsHermitian)
    (h : ∀ Z, cross V Z → rp D Z = 0) : D = 0 := by
  apply separating hv hd
  intro H hp ht
  rw [h _ (effect_cross hp ht true), h _ (effect_cross hp ht false), sub_zero]

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
