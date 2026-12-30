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

public import Papers.quantum_learning_and_measurement.LearnBridgePreparation
public import Papers.quantum_learning_and_measurement.LearnBridgeFocused

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Discard and signed Y measurement on the spin
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}

/-- `discard` is given by `pull prepZ (A (lift D))`. -/
def discard (A : Action (Q E)) (D : Op E) :=
  pull prepZ (A (lift D))

/-- `measureY` is given by `pull prepX (A (Y * lift D))`. -/
def measureY (A : Action (Q E)) (D : Op E) :=
  pull prepX (A (Y * lift D))

theorem pull_apply (P : E →L[ℂ] Q E) (D : Op (Q E)) (v : E) :
    pull P D v = ContinuousLinearMap.adjoint P (D (P v)) := rfl

theorem discard_diag (U V D : Op E) :
    discard (toEffect (diag U V)) D = effect U D := by
  apply ContinuousLinearMap.ext
  intro v
  rw [discard, pull_apply, prepZ_adjoint, toEffect_apply, star_diag, lift_diag,
    op_mul, op_mul, fst_diag, fst_diag, fst_diag, (prepZ_apply v).1,
    ContinuousLinearMap.star_eq_adjoint]
  rfl

theorem measureY_diag (U V D : Op E) :
    measureY (toEffect (diag U V)) D =
      effect (yBranch true U V) D - effect (yBranch false U V) D := by
  rw [y_signed]
  apply ContinuousLinearMap.ext
  intro v
  rw [measureY, pull_apply, prepX_adjoint, toEffect_apply, star_diag, lift_diag]
  simp only [op_mul, op_add, op_smul, fst_diag, snd_diag, fst_Y, snd_Y, (prepX_apply v).1,
    (prepX_apply v).2, ContinuousLinearMap.star_eq_adjoint, map_smul]
  match_scalars <;> ring_nf <;> rw [sq, halfRoot_sq] <;> ring

/-- `read` is given by `(2:ℂ)⁻¹ • (weightZ s • discard A D + measureY A D)`. -/
def read (s : Bool) (A : Action (Q E)) (D : Op E) :=
  (2:ℂ)⁻¹ • (weightZ s • discard A D + measureY A D)

/-- `signed` is given by `(2:ℂ)⁻¹ • (read s A D - read s B D)`. -/
def signed (s : Bool) (A B : Action (Q E)) (D : Op E) :=
  (2:ℂ)⁻¹ • (read s A D - read s B D)

theorem read_diag (s : Bool) (U V D : Op E) :
    read s (toEffect (diag U V)) D = Probe.component s U V D := by
  rw [read, discard_diag, measureY_diag]
  rfl

theorem signed_diag (s : Bool) {u : ℕ → Op E} (hu : Controlled u a)
    (hx : |x| ≤ 1) (D : Op E) :
    signed s (toEffect (diag (value u x) (value u (-x))))
      (toEffect (diag (value u (-x)) (value u x))) D = value (selected s u) x D := by
  have hv := reflected_controlled hu
  rw [signed, read_diag, read_diag, selected, value_mean (instrument_controlled s hu)
    ((instrument_controlled s hv).phase (by simp)) hx, value_phase _ (instrument_controlled s hv)
        hx,
    act_smul, act_add, act_smul, value_instrument s hu hx, value_instrument s hv hx,
    value_reflected, value_reflected, neg_neg, neg_one_smul, sub_eq_add_neg]


end QuantumLearning.Control.Spin
end

end Papers.quantum_learning_and_measurement
