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

public import Papers.quantum_learning_and_measurement.StopBridgeBranches

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Classical choice of a setting during the ordered experiment

A recorded alternative specifies the selected slots. Its completely
positive map can include ancillary operations, transcription of the
record, and discarding systems. The only causal constraints used are
normalization under independent channel substitutions and at most one
setting per time on each classical branch.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


namespace Declared
open Exclusive WordFamily

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (σ : I → Segment E)

/-- Abbreviation for `(a j).space × (a j).space`. -/
abbrev Sites {ι : Type} (a : ι → Gate E) (j : ι) := (a j).space × (a j).space

/-- `installed` is given by `StopHull.Unitary.matrix ((a j).U x)`. -/
def installed {ι : Type} (a : ι → Gate E) (x : E) (j : ι) : Mat (Sites a j) :=
  StopHull.Unitary.matrix ((a j).U x)

/-- Flexible in classical choice of a setting during the ordered experiment. -/
inductive Flexible (i : I) (α : Type) [Fintype α] [DecidableEq α] :
    (E → Mat α) → Prop
  | joint {Y : E → Mat α} (h : Joint σ i α Y) : Flexible i α Y
  | recorded {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
      {slots : Ω → Finset ι} {time : ι → ℕ} {a : ι → Gate E}
      {C : ∀ w, Operation (Row (Sites a) (slots w)) α}
      (ht : ClassicalTimes slots time (σ i).length)
      (ha : ∀ j, a j ∈ ((σ i).menu (time j)).choices)
      (hn : Normalized slots (fun j => (a j).slice) C) :
      Flexible i α (output slots C ∘ installed a)

theorem flexible_bound (v : E) : Bounded (Flexible σ) v (price σ v) := by
  intro i α _ _ Y h
  cases h with
  | joint h => exact joint_bound σ v i h
  | @recorded ι Ω _ _ _ slots time a C ht ha hn =>
    let f := fun t : ℝ => installed a (t • v)
    let S := fun j => (a j).slice
    have hp : ∀ t j, proc (S j) (f t j) := fun t j => (a j).choi_proc v t
    have hf : ∀ j, HasDerivAt (fun t => f t j) ((a j).velocity v) 0 :=
      fun j => (a j).choi_deriv v
    refine ⟨output_regular slots C hp hf,hn.mass_one hp,?_⟩
    exact ht.quantum (s := fun j => (a j).width v)
      (d := fun k => ((σ i).menu k).width v) hn hp hf
      (fun j => Classical.choice ((a j).lift v))
      (fun k _ => ((σ i).menu k).nonnegative v)
      (fun j => ((σ i).menu (time j)).width_le (ha j) v)

theorem flexible_includes : Includes σ (Flexible σ) := by
  intro i α _ _ Y h
  exact .joint h

namespace Schedules
variable (S : Schedules I)

theorem flexible : Benchmark (S.simple σ) (S.all (Flexible σ)) (S.attainable σ) (S.value σ) :=
  S.benchmark σ (flexible_includes σ) (flexible_bound σ)

theorem menu_maximum (v : E) :
    IsGreatest {r : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ),
      Physical (Flexible σ) S.paths P ∧ StopFilter.information (observe v P) = r}
      (S.value σ v) := S.sharp σ (flexible_includes σ) (flexible_bound σ) v

theorem menu_profile (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ v : E, g v = 1 ∧ (∀ w, g w = 1 → S.value σ v ≤ S.value σ w) ∧
      ((S.value σ v = 0 ∧ risks (S.all (Flexible σ)) g = ∅) ∨
       (0 < S.value σ v ∧ IsLeast (risks (S.all (Flexible σ)) g) (1 / S.value σ v) ∧
         1 / S.value σ v ∈ risks (Draw (S.simple σ)) g)) := (S.flexible σ).exact g hg

end Schedules
end Declared
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
