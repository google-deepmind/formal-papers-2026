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

public import Papers.quantum_learning_and_measurement.LearnBridgeQuiet

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Complete spin-only trials with local reset, suppression, and one reported bit
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}

/-- Finishing ignores all later interactions. An unmarked path resets the spin
in Z-plus and discards it. A marked path uses two possible schedules depending on
the sign coin, and a fair preparation coin for discard versus signed Y readout. -/
inductive Lab : ℝ → ℝ → Type
  | finish {l r : ℝ} (hl : l ≤ r) : Lab l r
  | skip {l b r : ℝ} (p : Path l b) (tail : Lab b r) : Lab l r
  | mark {l b r : ℝ} (s : Bool) (p q : Path l b) (tail : Lab b r) : Lab l r

/-- `Lab.score` in complete spin-only trials with local reset, suppression, and one reported bit.
-/
def Lab.score (M : Bath E a) : {l r : ℝ} → Lab l r → Op E
  | _, _, .finish _ => 1
  | _, _, .skip p tail => discard (p.read M) (tail.score M)
  | _, _, .mark s p q tail => signed s (p.read M) (q.read M) (tail.score M)

theorem Lab.norm (L : Lab l r) (M : Bath E a) : ‖L.score M‖ ≤ 1 := by
  induction L with
  | finish _ => exact ContinuousLinearMap.norm_id_le
  | skip p _ ih => exact (discard_bound (p.bound M) _).trans ih
  | mark s p q _ ih => exact (signed_bound s (p.bound M) (q.bound M) _).trans ih

omit [CompleteSpace E] in
theorem expect_bound {v : E} (hv : ‖v‖ = 1) (D : Op E) : ‖expect v D‖ ≤ ‖D‖ := by
  rw [expect_apply]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hv, one_mul]
  exact (D.le_opNorm v).trans_eq (by rw [hv,mul_one])

/-- `Lab.bit` is given by `coin imag (expect M.e (L.score M))`. -/
def Lab.bit (L : Lab l r) (imag : Bool) (M : Bath E a) :=
  coin imag (expect M.e (L.score M))

theorem Lab.bit_bounds (L : Lab l r) (imag : Bool) (M : Bath E a) :
    L.bit imag M ∈ Set.Icc (0:ℝ) 1 := by
  have hh := abs_le.mp ((abs_report imag (expect M.e (L.score M))).trans
    ((expect_bound M.unit _).trans (L.norm M)))
  unfold Lab.bit coin
  constructor <;> linarith


end QuantumLearning.Control.Spin
end

end Papers.quantum_learning_and_measurement
