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

public import Papers.quantum_learning_and_measurement.ReceiverSkyBudget

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Normalized area on a specified part of the crossing record
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open MeasureTheory

variable {A : Type*} [Fintype A] {S T : Set ℂ} {r v w : ℝ}

/-- `conditionalLabels` is given by `Grain.fraction r (f ⁻¹' {a} ∩ S) / Grain.fraction r S`. -/
def conditionalLabels (r : ℝ) (S : Set ℂ) (f : ℂ → A) (a : A) : ℝ :=
  Grain.fraction r (f ⁻¹' {a} ∩ S) / Grain.fraction r S

lemma conditional_law (hs : MeasurableSet S) (hi : S ⊆ impact r)
    (hp : 0 < Grain.fraction r S) {f : ℂ → A}
    (hf : ∀ i, MeasurableSet (f ⁻¹' {i})) : Law (conditionalLabels r S f) := by
  constructor
  · exact fun _ => div_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg) hp.le
  let F (i : A) := f ⁻¹' {i} ∩ S
  have hm (i : A) : MeasurableSet (F i) := (hf i).inter hs
  have hg (i : A) : volume (F i) ≠ ⊤ := disk_finite (inter_subset_right.trans hi)
  have hd : Pairwise (Function.onFun Disjoint F) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro z h1 h2
    exact hij ((show f z = i from h1.1).symm.trans (show f z = j from h2.1))
  have he : (⋃ a, F a) = S := by
    ext z
    constructor
    · intro h
      obtain ⟨a,ha⟩ := mem_iUnion.mp h
      exact ha.2
    exact fun h => mem_iUnion.mpr ⟨f z,rfl,h⟩
  have ht := measureReal_iUnion_fintype hd hm hg
  rw [he] at ht
  unfold conditionalLabels
  rw [← Finset.sum_div]
  apply (div_eq_one_iff_eq hp.ne').2
  unfold Grain.fraction
  rw [← Finset.sum_div]
  exact congrArg (· / volume.real (impact r)) ht.symm

lemma split_labels (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hi : S ⊆ impact r) {D : Set ℂ} (hd : MeasurableSet D) :
    Grain.fraction r (D ∩ (S \ T)) =
      Grain.fraction r (D ∩ S) - Grain.fraction r (D ∩ (S ∩ T)) := by
  rw [← inter_sdiff_assoc,fraction_inter (hd.inter hs) ht (inter_subset_right.trans hi)]
  rw [Set.inter_comm T,Set.inter_assoc]

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
