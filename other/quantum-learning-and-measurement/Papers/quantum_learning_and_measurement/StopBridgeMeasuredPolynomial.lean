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

public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredBroad
public import Papers.quantum_learning_and_measurement.StopBridgeFlexible

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
namespace Schedules
open QuantumLearning.Reset.Precision
variable {I : Type} {Q : I → Submodule ℝ (E → ℝ)} {S : Set (List I)} {i : I}
  {B : Declared.Blocks I E} [DecidableEq α]
namespace Settings
open WordFamily Exclusive Declared
variable {n m : ℕ}
/-- `polynomial` in the companion construction. -/
def polynomial (W : Submodule ℝ (E → ℝ)) : ℕ → Submodule ℝ (E → ℝ)
  | 0 => constants E
  | n+1 => polynomial W n ⊔ W * polynomial W n

theorem polynomial_fg (h : W.FG) (n : ℕ) : (polynomial W n).FG := by
  induction n with
  | zero => exact constants_fg _
  | succ n ih => exact ih.sup (h.mul ih)

theorem polynomial_mono (W : Submodule ℝ (E → ℝ)) : Monotone (polynomial W) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

theorem product {z : ι → E → ℂ} (T : Finset ι)
    (hz : ∀ i ∈ T, Contains W (z i)) :
    Contains (polynomial W T.card) (fun x => ∏ j ∈ T, z j x) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro L
    simp only [prod_empty,card_empty,polynomial,constants]
    exact Submodule.mem_span_singleton.mpr ⟨L 1,funext fun _ => mul_one _⟩
  | @insert i T hi ih =>
    have h := (hz i (mem_insert_self _ _)).bilinear
      (ih fun j hj => hz j (mem_insert_of_mem hj)) (LinearMap.mul ℝ ℂ)
    intro L
    simp only [prod_insert hi,card_insert_of_notMem hi,polynomial]
    exact (le_sup_right : W * polynomial W T.card ≤ polynomial W T.card ⊔ _) (h L)

omit [Fintype α] [DecidableEq α] in
theorem entry (hx : Contains W X) (a b : α) : Contains W (fun x => X x a b) :=
  fun L => hx (L.comp (entryLinearMap ℝ ℂ a b))

omit [DecidableEq α] [Fintype α] in
theorem matrix [Finite α] (h : ∀ a b, Contains W (fun x => X x a b)) : Contains W X := by
  classical
  let _ := Fintype.ofFinite α
  intro L
  have he : (fun x => L (X x)) = ∑ i, ∑ j, fun x => L (Matrix.single i j (X x i j)) := by
    funext x
    conv_lhs => rw [Matrix.matrix_eq_sum_single (X x)]
    simp only [map_sum,Finset.sum_apply]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    h i j (L.comp (Matrix.singleLinearMap ℝ i j))

end Settings
end Schedules
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
