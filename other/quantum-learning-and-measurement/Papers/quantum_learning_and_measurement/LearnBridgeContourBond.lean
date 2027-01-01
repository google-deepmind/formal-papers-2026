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

public import Papers.quantum_learning_and_measurement.LearnBridgeWickFour
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Ordered two-point functions on the entire time square
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
open QuantumLearning.Stationary.Dual

variable {G B C d : ℝ} {p : ℕ} {P Q : Spectrum ι M}
  {f g : List (Stamp ι) → ℂ} {l r : List (Stamp ι)}

/-- `bond` is given by `if atTime a z.1 ≤ atTime b z.2 then P.kernel a.2 b.2 (z.1-z.2) else
P.kernel b.2 a.2 (z.2-z.1)`. -/
def bond (P : Spectrum ι M) (a b : Slot ι) (z : Domain) :=
  if atTime a z.1 ≤ atTime b z.2 then P.kernel a.2 b.2 (z.1-z.2)
  else P.kernel b.2 a.2 (z.2-z.1)

theorem bond_bound (P : Spectrum ι M) (a b : Slot ι) (z : Domain) :
    ‖bond P a b z‖ ≤ M := by
  unfold bond
  split <;> exact P.kernel_bound _ _ _

theorem bond_strong (P : Spectrum ι M) (a b : Slot ι) : StronglyMeasurable (bond P a b) := by
  have he : MeasurableSet {z : Domain | atTime a z.1 ≤ atTime b z.2} :=
    (Timer.mk (some a) _ measurable_fst).compare (Timer.mk (some b) _ measurable_snd)
  exact StronglyMeasurable.ite he
    ((P.kernel_continuous a.2 b.2).comp (continuous_fst.sub continuous_snd)).stronglyMeasurable
    ((P.kernel_continuous b.2 a.2).comp (continuous_snd.sub continuous_fst)).stronglyMeasurable

theorem bond_agree (P : Spectrum ι M) (a b : Slot ι) (z : Domain) (hz : z ∈ area) :
    bond P a b z = pair P a b z ∧ bond P b a z.swap = pair P a b z := by
  have hn : atTime a z.1 ≠ atTime b z.2 :=
    fun h => (ne_of_gt (show z.2 < z.1 from hz.2)) (congrArg Stamp.date h)
  rcases b with ⟨_|_,i⟩
  · have h₁ := earlier_left hz a i
    have h₂ : ¬atTime a z.1 ≤ atTime (false,i) z.2 := fun hh => hn (le_antisymm hh h₁)
    simp [bond,pair,h₁,h₂]
  have h₁ := earlier_right hz a i
  have h₂ : ¬atTime (true,i) z.2 ≤ atTime a z.1 := fun hh => hn (le_antisymm h₁ hh)
  simp [bond,pair,h₁,h₂]

/-- `single` is given by `volume.restrict time`. -/
def single : Measure ℝ := volume.restrict time

instance finite_single : IsFiniteMeasure single := by unfold single time; infer_instance

theorem single_mass : single Set.univ = 1 := by
  simp [single,time,Real.volume_Ico]

instance probability_single : IsProbabilityMeasure single := ⟨single_mass⟩

/-- `cube` is given by `Measure.pi (fun _ : Fin k => single)`. -/
def cube (k : ℕ) := Measure.pi (fun _ : Fin k => single)

instance probability_cube (k : ℕ) : IsProbabilityMeasure (cube k) := by
  unfold cube
  infer_instance


end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
