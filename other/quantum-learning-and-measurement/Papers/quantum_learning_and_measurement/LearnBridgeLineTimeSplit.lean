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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineLayers

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Splitting two variable time integrals where the later coordinate changes
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

namespace Lines
namespace Expansion

open Wick
variable {ι Y : Type} [MeasurableSpace Y] {i : ι} {q t s a b B C : ℝ}
  {f g : List (Stamp ι) → ℂ} {c d : ℝ → ℝ} {k r : ℕ} {l : List (Stamp ι)}

open QuantumLearning.Control.Volterra
open Set

theorem slice_left (f : ℝ × ℝ → ℂ) (ht : t ∈ Ico 0 q) :
    (∫ s in Ico 0 q, firstLater.indicator f (t,s)) = ∫ s in Ico 0 t, f (t,s) := by
  calc
    _ = ∫ s in Ico 0 q, (Ico 0 t).indicator (fun s => f (t,s)) s := by
      refine setIntegral_congr_fun measurableSet_Ico fun s hs => ?_
      by_cases h : s < t <;> simp [firstLater,indicator,h,hs.1]
    _ = _ := by rw [setIntegral_indicator measurableSet_Ico,
      inter_eq_right.mpr (Ico_subset_Ico_right ht.2.le)]

theorem slice_right (f : ℝ × ℝ → ℂ) (ht : t ∈ Ico 0 q) :
    (∫ s in Ico 0 q, firstLaterᶜ.indicator f (s,t)) = ∫ s in Ico 0 t, f (s,t) := by
  calc
    _ = ∫ s in Ico 0 q, (Icc 0 t).indicator (fun s => f (s,t)) s := by
      refine setIntegral_congr_fun measurableSet_Ico fun s hs => ?_
      simp [firstLater,indicator,hs.1]
    _ = _ := by rw [setIntegral_indicator measurableSet_Icc,
      inter_eq_right.mpr (Icc_subset_Ico_right ht.2),
      integral_Ico_eq_integral_Ioc,integral_Icc_eq_integral_Ioc]

theorem slice (f : ℝ → ℝ → ℂ) (hi : Integrable (Function.uncurry f)
    ((volume.restrict (Ico 0 q)).prod (volume.restrict (Ico 0 q)))) :
    (∫ u in Ico 0 q, ∫ t in Ico 0 q, f u t) =
      (∫ u in Ico 0 q, ∫ t in Ico 0 u, f u t) +
      (∫ t in Ico 0 q, ∫ u in Ico 0 t, f u t) := by
  refine Eq.trans (integral_prod _ hi).symm ?_
  rw [← integral_add_compl measured hi,← integral_indicator measured,
    ← integral_indicator measured.compl,integral_prod _ (hi.indicator measured),
    integral_prod_symm _ (hi.indicator measured.compl)]
  exact congrArg₂ (·+·)
    (setIntegral_congr_fun measurableSet_Ico fun _ ht => slice_left _ ht)
    (setIntegral_congr_fun measurableSet_Ico fun _ ht => slice_right _ ht)


end Expansion
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
