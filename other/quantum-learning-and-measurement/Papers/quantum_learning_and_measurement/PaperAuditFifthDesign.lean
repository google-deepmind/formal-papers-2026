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

public import Papers.quantum_learning_and_measurement.PaperAuditFifthProjection
public import Papers.quantum_learning_and_measurement.PaperAuditFifthExposure

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A product of single-site coherences with controlled contrast
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Papers.quantum_learning_and_measurement.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


variable {ι : Type} [Fintype ι] {n : ι → Type} [∀ i, Fintype (n i)]
  {X Y W F : ∀ i, Mat (n i)} {T : ℝ}

/-- `fitted` has type `∀ i, Mat (n i)` in A product of single-site coherences with controlled
contrast. -/
def fitted (T : ℝ) (X Y W F : ∀ i, Mat (n i)) : ∀ i, Mat (n i) :=
  let c := centers X Y W
  let d := halves X Y W
  fun i => fit (exposure T c d) (c i) (d i) (F i) (W i)

variable [∀ i, DecidableEq (n i)] {V : Stream.Spaces n}

theorem fitted_gap (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i))
    (hf : ∀ i, tester (V i) (F i)) (W : ∀ i, Mat (n i)) (T : ℝ) :
    ‖(∏ i, (Y i * fitted T X Y W F i).trace) - ∏ i, (X i * fitted T X Y W F i).trace‖ / 2 =
      gap (exposure T (centers X Y W) (halves X Y W)) (centers X Y W) (halves X Y W) := by
  simp only [fitted, gap, centers, halves, pair_plus, pair_minus, fit_trace (hx _) (hf _),
    fit_trace (hy _) (hf _)]

/-- The existing readout certificate takes a numerator in units of sixths. -/
def realizesGap [DecidableEq ι] (V : Stream.Spaces n) (X Y : ∀ i, Mat (n i)) (g : ℝ) :=
  achievable V X Y (6*g)

variable [DecidableEq ι]

theorem realize_gap (hz : ∀ i, cross (V i) (W i))
    (hg : T ≤ ‖(∏ i, (Y i * W i).trace) - ∏ i, (X i * W i).trace‖ / 2) :
    realizesGap V X Y T := by
  have hb : 6 * T / 6 ≤ ‖(∏ i, (Y i * W i).trace) - ∏ i, (X i * W i).trace‖ / 2 := by
    linarith only [hg]
  exact ⟨W,readout hz hb⟩

theorem design_fifth [∀ i, Nonempty (n i)] (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i))
    (hw : ∀ i, cross (V i) (W i)) (ht : 0 < T) (ht' : T ≤ 1)
    {e : ℂ} (he : ‖e‖ = 1)
    (hs : price T * allowance X Y W ≤ (e * Stream.binaryContrast X Y W).re) :
    realizesGap V X Y (T/5) := by
  obtain ⟨Z,hz,ha,hl⟩ := improve hv hx hy hw (price_pos ht ht') he hs
  choose F hf using fun i => (show ∃ f, tester (V i) f from ⟨_, uniform_tester (hv i)⟩)
  have hp (i : ι) : Pair (centers X Y Z i) (halves X Y Z i) :=
    pair_of_cross (hx i) (hy i) (hz i)
  apply realize_gap (W := fitted T X Y Z F)
  · exact fun i => fit_cross (hp i) (hf i) (hz i) _
  · rw [fitted_gap hx hy hf]
    exact gap_fifth ht ht' hp ha hl

end QuantumLearning.Fifth
end

end Papers.quantum_learning_and_measurement
