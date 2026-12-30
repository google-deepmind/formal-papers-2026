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

public import Papers.quantum_learning_and_measurement.PaperAuditLabelProjection

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The conditional label estimate with a different source at every site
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

variable [Fintype n] [Fintype Ω] {H : Ω → Mat (ι → n)}

theorem separate_scores (hh : ∀ y, (H y).PosSemidef)
    (ht : normalized (fun _ : ι => V) (∑ y, H y))
    (hK : ∀ i, 0 < (s i).K) (hJ : ∀ i, 0 < (s i).J)
    (i : ι) (h : Ω → ℝ) :
    response s (report H h) i ^ 2 / (s i).J +
      (∑ j ∈ Finset.univ.erase i, response s (report H h) j ^ 2 / (s j).K) ≤
      report H (fun y => h y ^ 2) (tensor (basePoint s)) := by
  let r := response s (report H h)
  have hp := prediction_bound s hh ht i (r i/(s i).J) (fun j => r j/(s j).K) h
  have h₁ : (r i/(s i).J)^2 * (s i).J = r i^2/(s i).J := by
    have := hJ i
    field_simp
  have h₂ (j : ι) : (r j/(s j).K)^2 * (s j).K = r j^2/(s j).K := by
    have := hK j
    field_simp
  have h₃ (j : ι) : r j/(s j).K*r j = r j^2/(s j).K := by rw [div_mul_eq_mul_div,sq]
  have h₄ : 2*(r i/(s i).J)*r i = 2*(r i^2/(s i).J) := by
    rw [mul_assoc,div_mul_eq_mul_div,sq]
  change 2*(r i/(s i).J)*r i + 2*(∑ j ∈ Finset.univ.erase i,r j/(s j).K*r j) ≤ _ at hp
  simp only [h₁,h₂,h₃,h₄] at hp
  change r i^2/(s i).J + (∑ j ∈ Finset.univ.erase i,r j^2/(s j).K) ≤ _
  linarith only [hp]

theorem residual (hh : ∀ y, (H y).PosSemidef)
    (ht : normalized (fun _ : ι => V) (∑ y, H y))
    {C : ι → ℝ} (hC : ∀ i, 0 < C i) (hK : ∀ i, (s i).K = 1 / C i)
    (hJ : ∀ i, (s i).J = 1 / (1 + C i)) (i : ι) (h : Ω → ℝ) :
    response s (report H h) i ^ 2 +
      GuardedPhase.cost C (response s (report H h)) ≤
      report H (fun y => h y ^ 2) (tensor (basePoint s)) := by
  have pk (i : ι) : 0 < (s i).K := by rw [hK]; exact one_div_pos.mpr (hC i)
  have pj (i : ι) : 0 < (s i).J := by
    rw [hJ]; exact one_div_pos.mpr (add_pos zero_lt_one (hC i))
  have he := separate_scores s hh ht pk pj i h
  simp only [hJ,hK,one_div,div_inv_eq_mul] at he
  rw [GuardedPhase.cost,← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hm (j : ι) : response s (report H h) j ^ 2*C j =
      C j * response s (report H h) j ^ 2 := mul_comm _ _
  simp only [hm] at he
  linarith only [he]

end QuantumLearning.PaperAudit.Independent

end

end Papers.quantum_learning_and_measurement
