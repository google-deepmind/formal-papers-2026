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

public import Papers.quantum_learning_and_measurement.ReceiverSkyCaptureShare

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Mass attributable to a changed encounter outcome across any finite history
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

/-- A cohort consists of equal-mass packets with the uniform initial law.
The mass input is the original grain mass represented by the mean crossings,
not the mass present in a disk at a single time. -/
structure Cohort where
  /-- `Cohort.last` has type `ℝ`. -/
  last : ℝ
  /-- `Cohort.phase` has type `ℝ`. -/
  phase : ℝ
  /-- `Cohort.radius` has type `ℝ`. -/
  radius : ℝ
  /-- `Cohort.hr` has type `0 < radius`. -/
  hr : 0 < radius
  /-- `Cohort.delivered` has type `ℝ`. -/
  delivered : ℝ
  /-- `Cohort.nonnegative` has type `0 ≤ delivered`. -/
  nonnegative : 0 ≤ delivered

/-- `Cohort.run` is given by `Uniform.experiment c.last c.phase`. -/
def Cohort.run (c : Cohort) := Uniform.experiment c.last c.phase
/-- `Cohort.gross` is given by `c.delivered * causedShare c.run c.radius`. -/
def Cohort.gross (c : Cohort) := c.delivered * causedShare c.run c.radius
/-- `Cohort.net` is given by `c.delivered * netShare c.run c.radius`. -/
def Cohort.net (c : Cohort) := c.delivered * netShare c.run c.radius

/-- Solve for the mass offered to the rule given the mean mass delivered. -/
theorem Cohort.historical (c : Cohort) :
    ∃ M : ℝ, 0 ≤ M ∧ M * Grain.fraction c.radius (withWave c.run c.radius) = c.delivered ∧
      c.gross = M * Grain.fraction c.radius (gained c.run c.radius) ∧
      c.net = c.gross - M * Grain.fraction c.radius (lost c.run c.radius) := by
  have hp : 0 < Grain.fraction c.radius (withWave c.run c.radius) :=
    (share_bounds c.last c.phase c.hr).2.2.2.2
  let M := c.delivered / Grain.fraction c.radius (withWave c.run c.radius)
  have hM : M * Grain.fraction c.radius (withWave c.run c.radius) = c.delivered :=
    div_mul_cancel₀ _ hp.ne'
  have h := attributed_identity c.last c.phase c.hr M
  refine ⟨M,div_nonneg c.nonnegative hp.le,hM,?_⟩
  unfold net gross
  rw [← hM]
  refine ⟨h.1,?_⟩
  unfold Cohort.run
  rw [h.1]
  exact h.2

/-- No independence assumption across cohorts or uniform distribution
of dates or phases is needed. Each unit of delivered mass is counted once. -/
theorem history_mass {ι : Type} (s : Finset ι) (c : ι → Cohort) :
    let M := ∑ i ∈ s, (c i).delivered
    let G := ∑ i ∈ s, (c i).gross
    let D := ∑ i ∈ s, (c i).net
    M * (1292/10^38) ≤ G ∧ G ≤ M * (9668/10^38) ∧
    M * (24831/10^74) ≤ D ∧ D ≤ M * (153724/10^73) := by
  intro M G D
  unfold M G D
  simp only [Finset.sum_mul]
  refine ⟨Finset.sum_le_sum ?_,Finset.sum_le_sum ?_,Finset.sum_le_sum ?_,Finset.sum_le_sum ?_⟩
  all_goals
    intro i _
    obtain ⟨a,b,d,e,_⟩ := share_bounds (c i).last (c i).phase (c i).hr
    apply mul_le_mul_of_nonneg_left _ (c i).nonnegative
  · exact a.le
  · exact b.le
  · exact d.le
  · exact e.le

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
