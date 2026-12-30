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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkIdentity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Equal-width one-cell averaging for the two environments
-/

open Finset Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Control.Counterexample

open Spin Mesh Probe
variable {T t : ℝ} {q p n : ℕ}

/-- `merged` is given by `(1/2:ℝ) • early flag + (1/2:ℝ) • X`. -/
def merged (flag : Bool) : Op Space := (1/2:ℝ) • early flag + (1/2:ℝ) • X

theorem mean (hT : 0 < T) (flag : Bool) :
    (model T flag).meanField T (0:Fin 1) 0 = merged flag := by
  have hi : Volterra.Generator ((model T flag).field 0) 1 :=
    ⟨(model T flag).bochner _,(model T flag).bound _⟩
  have h₀ : Set.EqOn ((model T flag).field 0) (fun _ => early flag) (Set.Ico 0 (T/2)) := by
    intro s hs
    simp [model,pulse,Set.piecewise,hs.2]
  have h₁ : Set.EqOn ((model T flag).field 0) (fun _ => (X:Op Space)) (Set.Ico (T/2) T) := by
    intro s hs
    simp [model,pulse,Set.piecewise,not_lt.mpr hs.1]
  have he : cell T (0:Fin 1) = Set.Ico 0 T := by simp [cell,step]
  have hf : T - T/2 = T/2 := by ring
  have hg : T⁻¹ * (T/2) = 1/2 := by field_simp
  rw [Bath.meanField,he,← Set.Ico_union_Ico_eq_Ico (half_pos hT).le (half_le_self hT.le),
    setIntegral_union Set.Ico_disjoint_Ico_same measurableSet_Ico
      (Probe.Generator.local_integrable hi _ _) (Probe.Generator.local_integrable hi _ _),
    setIntegral_congr_fun measurableSet_Ico h₀,setIntegral_congr_fun measurableSet_Ico h₁,
    setIntegral_const,setIntegral_const]
  simp only [step,Nat.cast_one,div_one,Measure.real,Real.volume_Ico,sub_zero,hf,
    ENNReal.toReal_ofReal (half_pos hT).le,smul_add,smul_smul,hg]
  rfl

/-- `single` is given by `(model T flag).averaged hT 1`. -/
def single (hT : 0 < T) (flag : Bool) := (model T flag).averaged hT 1

theorem field (hT : 0 < T) (flag : Bool) (ht : t ∈ Set.Ico 0 T) :
    (single hT flag).field 0 t = merged flag := by
  refine ((model T flag).stepField_cell hT (i := (0:Fin 1)) ?_ 0).trans (mean hT flag)
  simpa [cell,step] using ht


end QuantumLearning.Control.Counterexample
end

end Papers.quantum_learning_and_measurement
