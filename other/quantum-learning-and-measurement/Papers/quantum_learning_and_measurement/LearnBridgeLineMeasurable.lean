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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineSlope

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Joint measurability in the classical seed and time
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

variable {Y : Type*} [MeasurableSpace Y] {F : Y → ℝ → Op H}

omit [CompleteSpace H] in
theorem primitive_measurable (hF : StronglyMeasurable (Function.uncurry F)) :
    StronglyMeasurable (fun p : Y × ℝ => ∫ s in Set.Ico 0 p.2, F p.1 s) := by
  let f := fun (p : Y × ℝ) s => (Set.Ico 0 p.2).indicator (F p.1) s
  have hi : StronglyMeasurable (Function.uncurry f) := by
    let W := {x : (Y × ℝ) × ℝ | 0 ≤ x.2 ∧ x.2 < x.1.2}
    have hW : MeasurableSet W := (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst.snd)
    have he : Function.uncurry f =
        W.indicator (fun x => F x.1.1 x.2) := by
      funext x
      by_cases h : x.2 ∈ Set.Ico 0 x.1.2
      · exact (Set.indicator_of_mem h _).trans (Set.indicator_of_mem (show x ∈ W from h) (fun x =>
          F x.1.1 x.2)).symm
      exact (Set.indicator_of_notMem h _).trans
        (Set.indicator_of_notMem (show x ∉ W from h) (fun x => F x.1.1 x.2)).symm
    rw [he]
    exact (hF.comp_measurable (measurable_fst.fst.prodMk measurable_snd)).indicator hW
  simpa only [f,integral_indicator measurableSet_Ico] using
    hi.integral_prod_right (ν := volume)

omit [CompleteSpace H] in
theorem terms_measurable (hF : StronglyMeasurable (Function.uncurry F)) (k : ℕ) :
    StronglyMeasurable (fun p : Y × ℝ => iter (F p.1) 0 k p.2) := by
  induction k with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
    exact primitive_measurable (F := fun y t => F y t * iter (F y) 0 k t) (hF.mul ih)

theorem endpoint_measurable (hF : StronglyMeasurable (Function.uncurry F))
    (hf : ∀ y, ∃ a, Generator (F y) a) :
    StronglyMeasurable (fun y => evolve (F y) 0 1) := by
  have he (y) : evolve (F y) 0 1 = ∑' k, iter (F y) 0 k 1 := by
    obtain ⟨a,ha⟩ := hf y
    exact (evolve_sum ha zero_le_one).tsum_eq.symm
  simp_rw [he]
  exact StronglyMeasurable.tsum (fun k => (terms_measurable hF k).comp_measurable
    (measurable_id.prodMk measurable_const))

namespace Setting
variable (D : Setting H G)

theorem drive_measurable (n : ℤ) :
    StronglyMeasurable (fun p : Seed × ℝ => D.drive p.1 n p.2) :=
  (waveAt_continuous n).stronglyMeasurable.smul
    (D.base_strong.comp_measurable measurable_snd)

theorem lin_measurable (n : ℤ) :
    StronglyMeasurable (fun p : Seed × ℝ => D.lin p.1 n p.2) :=
  (ContinuousLinearMap.apply ℂ H D.input).continuous.comp_stronglyMeasurable
    (primitive_measurable (F := fun g => D.drive g n) (D.drive_measurable n))

theorem out_measurable (n : ℤ) (x : ℝ) :
    StronglyMeasurable (fun g => D.out g n x 1) :=
  (ContinuousLinearMap.apply ℂ H D.input).continuous.comp_stronglyMeasurable
    (endpoint_measurable (F := fun g => pulse (D.drive g n) x)
      ((D.drive_measurable n).const_smul x) (fun g => ⟨_,(D.driven g n).pulsed x⟩))

theorem move_measurable (n : ℤ) (x : ℝ) :
    StronglyMeasurable (fun g => D.displacement g n x 1) :=
  (D.out_measurable n x).sub stronglyMeasurable_const


end Setting
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
