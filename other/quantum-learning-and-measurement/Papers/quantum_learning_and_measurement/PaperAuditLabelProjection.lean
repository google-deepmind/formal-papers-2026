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

public import Papers.quantum_learning_and_measurement.PaperAuditLabelCondition

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The best linear prediction from all the other labels
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Independent

open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Stream
open _root_.Papers.quantum_learning_and_measurement.Phase.Metrology (effects_psd)
open QuantumLearning.Reset.Labels
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

variable {ι n Λ Ω : Type} [Fintype ι] [Fintype Λ] [DecidableEq n]
  {V : Submodule ℝ (Mat n)} (s : ι → Source Λ V)

variable [DecidableEq ι]


theorem expect_linear (i : ι) (A : Mat n) (g : Mat (ι → n) →ₗ[ℝ] ℝ) :
    (∑ z : ι → Λ, law s z * g (slot (branch s z) i A)) =
    g (slot (basePoint s) i A) := by
  have h := congrArg g (replace_one s i A)
  simpa only [map_sum,map_smul,smul_eq_mul] using h

theorem expect_predicted (i : ι) (t : ι → ℝ) (g : Mat (ι → n) →ₗ[ℝ] ℝ) :
    (∑ z : ι → Λ, law s z * predicted s (Finset.univ.erase i) t z *
       g (slot (branch s z) i (s i).X)) =
    ∑ j ∈ Finset.univ.erase i, t j * g (slot (basePoint s) j (s j).D) := by
  simp only [predicted,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := congrArg g (replace_scored s (Finset.ne_of_mem_erase hj))
  simp only [map_sum,map_smul,smul_eq_mul] at h
  rw [← h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [Fintype n] [Fintype Ω] {H : Ω → Mat (ι → n)}

/-- `response` is given by `g (slot (basePoint s) j (s j).D)`. -/
def response (g : Mat (ι → n) →ₗ[ℝ] ℝ) (j : ι) := g (slot (basePoint s) j (s j).D)

theorem prediction_bound (hh : ∀ y, (H y).PosSemidef)
    (ht : normalized (fun _ : ι => V) (∑ y, H y)) (i : ι)
    (a : ℝ) (t : ι → ℝ) (h : Ω → ℝ) :
    2*a * response s (report H h) i +
    2 * (∑ j ∈ Finset.univ.erase i, t j * response s (report H h) j) ≤
    a^2*(s i).J + report H (fun y => h y ^ 2) (tensor (basePoint s)) +
    ∑ j ∈ Finset.univ.erase i, t j ^ 2*(s j).K := by
  have he := Finset.sum_le_sum (s:=Finset.univ) fun z _ =>
    single_law s hh ht i a (predicted s (Finset.univ.erase i) t) h z
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,expect_linear,expect_predicted,
    mass,mul_one,square_mean] at he
  have hx : slot (basePoint s) i (s i).X = tensor (basePoint s) := by
    change tensor (Function.update (basePoint s) i ((basePoint s) i)) = _
    rw [Function.update_eq_self]
  rw [hx] at he
  exact he

end QuantumLearning.PaperAudit.Independent

end

end Papers.quantum_learning_and_measurement
