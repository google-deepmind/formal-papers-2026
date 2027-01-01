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

public import Papers.quantum_learning_and_measurement.WordSelectionBlock

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two signs give linear matrix inequalities for a device price
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate

open WordContour WordArms
variable {n : Type} [Fintype n] [DecidableEq n]
    {S : Submodule ℝ (Mat n)} {V W X D Z : Mat n}
    {r b K : ℝ}

theorem charge_iff (hr : 0 < r) (hf : tester S X)
    (hv : proc S (V * Vᴴ)) (hd : rp X (W * Vᴴ + V * Wᴴ) = 0) :
    charge V W r X ≤ K ↔
    ampSq X (V+(r * Complex.I) • W) ≤ 1 + K ∧
    ampSq X (V+((-r:ℝ) * Complex.I) • W) ≤ 1 + K := by
  rw [amplitude_expansion hf hv hd, amplitude_expansion hf hv hd]
  simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_re, mul_zero, add_zero,
    neg_sq]
  rw [WordArms.charge]
  rcases le_total 0 (tag V W X) with h|h
  · rw [abs_of_nonneg h]
    constructor
    · intro hh
      constructor <;> linarith only [hh, mul_nonneg hr.le h]
    · rintro ⟨ha,_⟩
      linarith only [ha]
  rw [abs_of_nonpos h]
  constructor
  · intro hh
    constructor <;> linarith only [hh,mul_nonpos_of_nonneg_of_nonpos hr.le h]
  · rintro ⟨_,ha⟩
    linarith only [ha]

end QuantumLearning.WordSelection


end

end Papers.quantum_learning_and_measurement
