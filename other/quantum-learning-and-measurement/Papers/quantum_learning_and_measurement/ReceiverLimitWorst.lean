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

public import Papers.quantum_learning_and_measurement.ReceiverLimitPrecision

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Worst precision of one fixed setting against a refitted final readout
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


variable {δ c γ u : ℝ} {w : Fit} {F : Row → ℝ}

theorem example_allowed (hd : 0 ≤ δ) : Allowed δ (applied δ parts) := by
  obtain ⟨he,ho,hp⟩ := example_legal hd
  exact ⟨parts_plan _,by rwa [flat_field,parts_flat],by rwa [flat_field,parts_flat],
    by rwa [flat_field,parts_flat]⟩

theorem worst_range (ht : Test rows δ c γ F) (hu : CeilingTest δ u)
    (hd : δ ≤ 1 / 1000) (hw : Window storeFit.center storedRadius w)
    (he : best Stored location = planValue w selected) :
    γ ≤ worst w δ ∧ worst w δ < u := by
  let gs := applied δ parts
  have hg : Allowed δ gs := example_allowed ht.error
  have hm : relative w (0,0) gs ∈ ratios w δ := ⟨gs,(0,0),hg,rfl⟩
  have hl : ∀ y ∈ ratios w δ, γ ≤ y := by
    rintro _ ⟨g,q,h,rfl⟩
    exact (ht.relative_bound hd hw h q).le
  refine ⟨le_csInf ⟨_,hm⟩ hl,lt_of_le_of_lt (csInf_le ⟨γ,hl⟩ hm) ?_⟩
  rw [relative,div_lt_iff₀ (hg.positive hd w _),← mul_assoc]
  unfold gs
  rw [flat_field,parts_flat]
  exact hu.example hw he (ht.signal hw hg)

theorem worst_gain :
    ∃ w, Inside storeFit.center storedRadius w ∧
      (∀ v, planValue w selected ≤ planValue v selected) ∧
      best Stored location = planValue w selected ∧
      466886/100000 ≤ worst w (1/10000) ∧ worst w (1/10000) < 466949/100000 ∧
      40189/10000 ≤ worst w (1/1000) ∧ worst w (1/1000) < 40815/10000 := by
  obtain ⟨w,hw,hm,_,_,_,_,he⟩ := stored_exact
  have ht := worst_range fine_test fine_ceiling (by norm_num) hw.closed he
  exact ⟨w,hw,hm,he,ht.1,ht.2,worst_range wide_test wide_ceiling le_rfl hw.closed he⟩

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
