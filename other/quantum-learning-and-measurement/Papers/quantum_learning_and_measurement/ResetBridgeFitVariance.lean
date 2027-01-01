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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitImplementation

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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {μ : E} {a : Ω → E} {p : Eval n E}


/-- `risk` is given by `‖x - μ‖ ^ 2`. -/
def risk (μ x : E) := ‖x - μ‖ ^ 2

/-- `Centered` is given by `∀ x : E, L (fun y => inner ℝ x (y-μ)) = 0`. -/
def Centered (L : (E → ℝ) → ℝ) (μ : E) : Prop :=
  ∀ x : E, L (fun y => inner ℝ x (y-μ)) = 0

lemma variance_identity (r : Ω → ℝ) (hr : ∑ i, r i = 1) (ha : ∑ i, r i • a i = μ) :
    ∑ i, r i * risk μ (a i) = (∑ i, r i * ‖a i‖ ^ 2) - ‖μ‖ ^ 2 := by
  have h : ∑ i, r i * inner ℝ (a i) μ = ‖μ‖ ^ 2 := by
    simp only [← real_inner_smul_left, ← sum_inner, ha, real_inner_self_eq_norm_sq]
  simp only [risk, norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  simp_rw [mul_left_comm (r _) 2,← Finset.mul_sum, h,← Finset.sum_mul,hr]
  ring

omit [DecidableEq n] [Nonempty n] [Fintype n] in
lemma centered_draw {r : Mat n → Ω → ℝ} (hr : ∑ i, r X i = 1)
    (ha : ∑ i, r X i • a i = μ) : Centered (mapped (draw r) a X) μ := by
  intro x
  simp only [mapped,draw, ← real_inner_smul_right, ← inner_sum,smul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_smul,hr,one_smul,ha,sub_self,inner_zero_right]

omit [DecidableEq n] [Nonempty n] [Fintype n] in
lemma variance_draw {r : Mat n → Ω → ℝ} (hr : ∑ i, r X i = 1)
    (ha : ∑ i, r X i • a i = μ) :
    mapped (draw r) a X (risk μ) ≤ ∑ i, r X i * ‖a i‖ ^ 2 :=
  (variance_identity _ hr ha).le.trans (sub_le_self _ (sq_nonneg _))

omit [Nonempty n] in
lemma phase_variance (hz : cross V Z) (hx : proc V X) (m : ℕ) :
    Centered (mapped (phase m Z) read X) (z Z X ^ m) ∧
      mapped (phase m Z) read X (risk (z Z X ^ m)) ≤ 4 := by
  have h := (phase_law hz hx m).2
  refine ⟨centered_draw h (read_mean _), ?_⟩
  unfold phase
  refine (variance_draw (r := fun T i => prob (z Z T ^ m) i) (a := read)
    (X := X) h (read_mean (z Z X ^ m))).trans ?_
  simp only [read_norm, ← Finset.sum_mul, h]
  norm_num

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
