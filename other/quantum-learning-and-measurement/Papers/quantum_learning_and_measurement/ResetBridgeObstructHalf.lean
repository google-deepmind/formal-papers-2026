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

public import Papers.quantum_learning_and_measurement.ResetBridgeObstructWave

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


namespace Compete

open Fit
variable {α β ι Ω : Type} [Fintype Ω] {R N M : ℕ}
variable {p q s r ξ ε u v θ : ℝ}

variable {P : Eval n α} {d : α → ℝ}
variable {G : Batch n k → Ω → ℝ} {c : Ω → ℕ}

variable {A B : Mat n}

variable {F : ℝ → Mat n} {a x y z : ℝ}
open Real

theorem wave_half (h : ∀ t, 0 ≤ wave a x y t) (r : ℝ) :
    (√(wave a x y (-r)) - √(wave a x y r))^2 ≤ r^2 * wave a x y π := by
  have he : wave a x y (-r) * wave a x y r - (a*cos r+x)^2 =
      (a^2-(x^2+y^2)) * sin r^2 := by
    rw [wave,wave,cos_neg,sin_neg,Real.sin_sq]
    ring_nf
    rw [Real.sin_sq]
    ring
  have ht : a*cos r+x ≤ √(wave a x y (-r)) * √(wave a x y r) := by
    rw [← Real.sqrt_mul (h _)]
    exact Real.le_sqrt_of_sq_le (by
      linarith only [he,mul_nonneg (sub_nonneg.mpr (wave_cone h)) (sq_nonneg (sin r))])
  rw [root_sq (h _) (h _)]
  have hl : 2 * (1-cos r) ≤ r^2 := by
    linarith only [one_sub_sq_div_two_le_cos (x := r)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (h π))
  rw [wave_pi]
  unfold wave at ht ⊢
  rw [cos_neg,sin_neg] at ht ⊢
  linarith only [ht]

/-- Fields of `Arc` for the companion construction: `left`, `right`, `other`, `test`. -/
structure Arc (V : Submodule ℝ (Mat n)) (X Y Z : Mat n) (r : ℝ) : Prop where
  /-- `Arc.left` has type `proc V X`. -/
  left : proc V X
  /-- `Arc.right` has type `proc V Y`. -/
  right : proc V Y
  /-- `Arc.other` has type `proc V Z`. -/
  other : proc V Z
  /-- `Arc.test` in the companion construction. -/
  test : ∀ L : Mat n →ₗ[ℝ] ℝ, (∀ W, proc V W → 0 ≤ L W) →
    (√(L X) - √(L Y))^2 ≤ r^2 * L Z

omit [Nonempty n] [Fintype n] in
lemma Arc.symm (h : Arc V X Y Z r) : Arc V Y X Z r := by
  refine ⟨h.right,h.left,h.other,fun L hL => ?_⟩
  rw [sub_sq_comm]
  exact h.test L hL

omit [Nonempty n] [Fintype n] in
theorem Harmonic.arc (h : Harmonic V F) (s t : ℝ) :
    Arc V (F s) (F t) (F ((s+t)/2+π)) ((t-s)/2) := by
  refine ⟨h.physical _,h.physical _,h.physical _,fun L hL => ?_⟩
  obtain ⟨a,x,y,he⟩ := h.shift L ((s+t)/2)
  have hh (u : ℝ) : 0 ≤ wave a x y u := (hL _ (h.physical _)).trans_eq (he u)
  have hb := wave_half hh ((t-s)/2)
  rw [← he,← he,← he, show (s+t)/2 + -((t-s)/2) = s by ring,
    show (s+t)/2 + (t-s)/2 = t by ring] at hb
  exact hb

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
