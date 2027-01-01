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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockContour
public import Papers.quantum_learning_and_measurement.LearnBridgeLineFace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Inserting a field from any of the control channels
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
namespace Dyson

open Wick
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Series (bound bound_sum)
open Lines.Expansion (subset_unit slice face face_bound fluxAt flux_int heisenberg Ahead)
variable {ι Y : Type} [Fintype ι] [MeasurableSpace Y] {q t s a b B C : ℝ}
  {f g : List (Stamp ι) → ℂ} {k r n : ℕ} {l : List (Stamp ι)}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M G : ℝ} (R : Receiver ι H G)

include R in
theorem nonneg : 0 ≤ G :=
  (sum_nonneg fun i _ => R.nonneg i).trans R.total

/-- `act` is given by `∑ v : Slot ι, (R.strength v.2 : ℂ) * f (atTime v t :: l)`. -/
def act (t : ℝ) (f : List (Stamp ι) → ℂ) (l : List (Stamp ι)) :=
  ∑ v : Slot ι, (R.strength v.2 : ℂ) * f (atTime v t :: l)

/-- `push` is given by `∫ t in Set.Ico 0 q, act R t f l`. -/
def push (q : ℝ) (f : List (Stamp ι) → ℂ) (l : List (Stamp ι)) :=
  ∫ t in Set.Ico 0 q, act R t f l

theorem act_regular {u : Y → ℝ} (hu : Measurable u)
    {F : Y → List (Stamp ι) → ℂ} (hf : RegularOn F) :
    RegularOn (fun y => act R (u y) (F y)) := by
  intro L
  exact Finset.stronglyMeasurable_fun_sum univ fun v _ =>
    (show StronglyMeasurable (fun _ : Y => (R.strength v.2 : ℂ))
      from stronglyMeasurable_const).mul (hf (⟨some v,u,hu⟩ :: L))

theorem act_local (hb : 0 ≤ B) (h : ∀ v, ‖f (atTime v t :: l)‖ ≤ B) :
    ‖act R t f l‖ ≤ 2*G*B := by
  have ht : ∑ v : Slot ι, R.strength v.2 ≤ 2 * G := by
    rw [Fintype.sum_prod_type]
    simpa [two_mul] using mul_le_mul_of_nonneg_left R.total zero_le_two
  refine (norm_sum_le _ _).trans ((sum_le_sum fun v _ => ?_).trans
    ((sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right ht hb)))
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (R.nonneg _)]
  exact mul_le_mul_of_nonneg_left (h v) (R.nonneg _)

theorem act_bound (h : Tested f B) (t : ℝ) (l : List (Stamp ι)) :
    ‖act R t f l‖ ≤ 2*G*B :=
  act_local R h.nonneg (fun _ => h.bounded _)

theorem act_int (h : Tested f B) (q : ℝ) (l : List (Stamp ι)) :
    IntegrableOn (fun t => act R t f l) (Set.Ico 0 q) := by
  have he := act_regular R measurable_id (h.regular (Y := ℝ)) (l.map Timer.fixed)
  simp_rw [read_fixed] at he
  exact (integrableOn_const (C := 2*G*B) (by simp [Real.volume_Ico])).mono'
    he.aestronglyMeasurable (Eventually.of_forall fun t => act_bound R h t l)

theorem act_test (h : Tested f B) (t : ℝ) : Tested (act R t f) (2*G*B) := by
  refine ⟨act_regular R measurable_const h.regular,?_,act_bound R h t⟩
  intro l r hp
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (h.symmetric (List.Perm.cons _ hp))


end Dyson
end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
