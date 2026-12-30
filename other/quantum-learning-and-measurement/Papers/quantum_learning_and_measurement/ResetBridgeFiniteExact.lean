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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteScale

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Connecting each integer certificate to the exact three-call objective
-/

noncomputable section
namespace QuantumLearning.GatePair.Three.FiniteTest

open Set Filter Topology

/-- `prob` is given by `atScale w.p`. -/
def prob (w : Row) := atScale w.p
/-- `stop` is given by `atScale w.t`. -/
def stop (w : Row) := atScale w.t
/-- `limitValue` is given by `limiting (prob w) (stop w)`. -/
def limitValue (w : Row) := limiting (prob w) (stop w)
/-- `directValue` is given by `result probe (prob w) (overlapAt probe (prob w) (stop w)) /
probe.θ`. -/
def directValue (w : Row) :=
  result probe (prob w) (overlapAt probe (prob w) (stop w)) / probe.θ
/-- `discrepancy` is given by `|limitValue w - directValue w|`. -/
def discrepancy (w : Row) := |limitValue w - directValue w|

theorem calibration (w : Row) (h : domainOK w = true) :
    atScale w.a = 1 - prob w ∧ atScale w.u = 1 - stop w ∧
    hiE * stop w ≤ 1 - prob w ∧ hiE * (1 - stop w) ≤ prob w ∧
    Domain probe (prob w) (stop w) := by
  obtain ⟨ha,hu,h1,h2⟩ := domain_transfer w h
  have he : atScale w.a = 1 - prob w := eq_sub_iff_add_eq.mpr ha
  have hf : atScale w.u = 1 - stop w := eq_sub_iff_add_eq.mpr hu
  rw [he] at h1
  rw [hf] at h2
  have hp : prob w ∈ Icc (0:ℝ) 1 :=
    ⟨scaled_nonneg _,sub_nonneg.mp (he ▸ scaled_nonneg w.a)⟩
  have ht : stop w ∈ Icc (0:ℝ) 1 :=
    ⟨scaled_nonneg _,sub_nonneg.mp (hf ▸ scaled_nonneg w.u)⟩
  exact ⟨he,hf,h1,h2,feasible hp ht h1 h2⟩

theorem scaled_finite (w : Row) (h0 : domainOK w = true) (h1 : insideOK w = true)
    (h2 : earlyOK w = true) (h3 : lateOK w = true) :
    directValue w ∈ Icc (atScale w.eLo + atScale w.lLo) (atScale w.eHi + atScale w.lHi) := by
  obtain ⟨ha,hu,hA,hB,h⟩ := calibration w h0
  have hI := inside_transfer w h1
  rw [hu] at hI
  have hE := early_transfer w h2
  rw [ha] at hE
  have hL := late_transfer w h3
  rw [hu] at hL
  obtain ⟨hlo,hhi⟩ := late_bounds h (scaled_nonneg w.dLo) (scaled_nonneg w.dHi)
    hI.1 hI.2 hB hL.1
  have he₁ := hE.1.trans (early_bounds h hA).1
  have he₂ := (early_tight h).trans hE.2
  have hl₁ := hL.2.1.trans hlo
  have hl₂ := hhi.trans hL.2.2
  change (entry _ _ h).value ∈ _
  rw [Candidate.payoff]
  exact ⟨add_le_add (Real.le_sqrt_of_sq_le he₁) (Real.le_sqrt_of_sq_le hl₁),
    add_le_add (Real.sqrt_le_iff.mpr ⟨scaled_nonneg _,he₂⟩)
      (Real.sqrt_le_iff.mpr ⟨scaled_nonneg _,hl₂⟩)⟩

end QuantumLearning.GatePair.Three.FiniteTest


end

end Papers.quantum_learning_and_measurement
