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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitFinal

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

variable {α β γ ι : Type} {R N M : ℕ}


/-- `accepted` is given by `{X | X ∈ retain V h Y ∧ Coherent V b η X W}`. -/
def accepted (V : Submodule ℝ (Mat n)) (b : ℕ) (h η : ℝ) (Y W : Mat n) :=
  {X | X ∈ retain V h Y ∧ Coherent V b η X W}

/-- `chooseModel` has type `Model V` in the companion construction. -/
def chooseModel (V : Submodule ℝ (Mat n)) (b : ℕ) (h η : ℝ) (Y W : Mat n) :
    Model V := by
  classical
  exact if he : (accepted V b h η Y W).Nonempty then
    ⟨he.choose, he.choose_spec.1.1⟩ else ⟨1,proc_one V⟩

omit [Nonempty n] in
lemma chosen {W : Mat n} (hx : X ∈ accepted V b h η Y W) :
    (chooseModel V b h η Y W).val ∈ accepted V b h η Y W := by
  have he : (accepted V b h η Y W).Nonempty := ⟨X,hx⟩
  rw [chooseModel,dite_eq_left he]
  exact he.choose_spec

/-- `certified` is given by `jOne V (mid X Z) (Z-X) ≤ 20*h^2 ∧
_root_.Papers.quantum_learning_and_measurement.Phase.R V b (mid X Z) (Z-X) ≤ 4*η`. -/
def certified (V : Submodule ℝ (Mat n)) (b : ℕ) (h η : ℝ) (X Z : Mat n) : Prop :=
  jOne V (mid X Z) (Z-X) ≤ 20*h^2 ∧ _root_.Papers.quantum_learning_and_measurement.Phase.R V b (mid
      X Z) (Z-X) ≤ 4*η

theorem certify {W : Mat n} (hv : traceless V) (hy : proc V Y) (hb : 0 < b)
    (he : 0 ≤ η) (he' : η ≤ 1 / 8)
    (hx : X ∈ accepted V b h η Y W) (hz : Z ∈ accepted V b h η Y W) :
    certified V b h η X Z :=
  ⟨jOne_small hv hy hx.1 hz.1, R_small hv hb he he' hx.1.1 hz.1.1 hx.2 hz.2⟩

theorem certified.bound (hv : traceless V) (hx : proc V X) (hz : proc V Z)
    (hc : certified V b h η X Z) :
    proxySq V X Z b ≤ max (20*h^2) (16*η^2/b) := by
  have hr := R_nonneg b hv (hx.mid hz) (hz.1.isHermitian.sub hx.1.isHermitian)
  apply max_le_max hc.1
  exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ hr hc.2 2).trans_eq
    (by ring)) (Nat.cast_nonneg _)

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
