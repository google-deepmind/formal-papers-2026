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

public import Papers.quantum_learning_and_measurement.ResetBridgeDistribution

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The stopping information and the largest declared sum of squares
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

variable {L : ℕ} {m : Menu}


namespace Menu

variable {q : Fin m.L → ℝ}

theorem Law.exhausted (h : m.Law q) {j : Fin m.L} (hj : Final m.allowed j)
    {i : Fin m.L} (hi : j < i) : tailMass q i.castSucc = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  have hk' : i ≤ k := by simpa [mem_past] using hk
  exact h.2.2 _ (hj.2 _ (hi.trans_le hk'))

theorem Law.signal_le (h : m.Law q) {j : Fin m.L} (hj : Final m.allowed j) :
    m.signal q ≤ width m.γ j.succ := by
  rw [signal,width,← Finset.sum_subset (Finset.subset_univ (past j.succ))]
  · exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (m.γ i).nonneg
      (Real.sqrt_le_one.mpr (h.at_most _))
  · intro i _ hi
    have ht : j < i := by simpa [mem_past] using hi
    rw [h.exhausted hj ht,Real.sqrt_zero,mul_zero]

theorem maximizer (m : Menu) (f : Fin m.L → ℝ) :
    ∃ i, m.allowed i ∧ ∀ j, m.allowed j → f j ≤ f i := by
  obtain ⟨i,hi,h⟩ := m.minimizer fun j => -f j
  exact ⟨i,hi,fun j hj => neg_le_neg_iff.mp (h j hj)⟩

end Menu

namespace Tree
variable {next : Fin m.L → Tree}

/-- `info` in the stopping information and the largest declared sum of squares. -/
def info : Tree → ℝ
  | .done => 0
  | .node m next => m.best fun i => (next i).info

/-- `energy` is given by `fun i => (width m.γ i.succ)^2 + (next i).energy f (m.maximizer
f).choose`. -/
def energy : Tree → ℝ
  | .done => 0
  | .node m next =>
    let f := fun i => (width m.γ i.succ)^2 + (next i).energy
    f (m.maximizer f).choose

theorem info_max (m : Menu) (next : Fin m.L → Tree) :
    (∃ q, m.Law q ∧ (node m next).info =
      m.signal q ^ 2 + ∑ i, q i * (next i).info) ∧
    ∀ q, m.Law q → m.signal q ^ 2 + ∑ i, q i * (next i).info ≤ (node m next).info := by
  obtain ⟨⟨q,hq,h⟩,hu⟩ := m.attains (fun i => (next i).info)
  rw [info]
  exact ⟨⟨q,hq,h.symm⟩,fun q hq => hu ⟨q,hq,rfl⟩⟩

theorem energy_max (m : Menu) (next : Fin m.L → Tree) :
    (∃ i, m.allowed i ∧ (node m next).energy =
      (width m.γ i.succ)^2 + (next i).energy) ∧
    ∀ i, m.allowed i → (width m.γ i.succ)^2 + (next i).energy ≤ (node m next).energy := by
  let f := fun i => (width m.γ i.succ)^2 + (next i).energy
  rw [energy]
  exact ⟨⟨_,(m.maximizer f).choose_spec.1,rfl⟩,(m.maximizer f).choose_spec.2⟩

theorem point_bound (next : Fin m.L → Tree) {i : Fin m.L} (hi : m.allowed i) :
    (width m.γ i.succ)^2 + (next i).info ≤ (node m next).info := by
  have h := (info_max _ next).2 (m.point i) (Menu.point_law hi)
  rw [m.point_signal] at h
  simpa [Menu.point] using h

theorem energy_nonneg (t : Tree) : 0 ≤ t.energy := by
  induction t with
  | done => exact le_rfl
  | node m next ih =>
    obtain ⟨i,_,he⟩ := (energy_max m next).1
    rw [he]
    exact add_nonneg (sq_nonneg _) (ih i)

theorem energy_le (t : Tree) : t.energy ≤ t.info := by
  induction t with
  | done => exact le_rfl
  | node m next ih =>
    obtain ⟨i,hi,he⟩ := (energy_max m next).1
    rw [he]
    exact (add_le_add le_rfl (ih i)).trans (point_bound _ hi)

theorem info_nonneg (t : Tree) : 0 ≤ t.info := t.energy_nonneg.trans t.energy_le

theorem width_le (next : Fin m.L → Tree) {i : Fin m.L} (hi : m.allowed i) :
    width m.γ i.succ ≤ Real.sqrt (node m next).energy :=
  Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (next i).energy_nonneg).trans
    ((energy_max m next).2 i hi))

theorem info_child (next : Fin m.L → Tree) {i : Fin m.L} (hi : m.allowed i) :
    (next i).info ≤ (node m next).info :=
  (le_add_of_nonneg_left (sq_nonneg _)).trans (point_bound next hi)

theorem energy_child (next : Fin m.L → Tree) {i : Fin m.L} (hi : m.allowed i) :
    (next i).energy ≤ (node m next).energy :=
  (le_add_of_nonneg_left (sq_nonneg _)).trans ((energy_max m next).2 i hi)

theorem signal_le (next : Fin m.L → Tree) {q} (hq : m.Law q) :
    m.signal q ≤ Real.sqrt (node m next).energy := by
  obtain ⟨j,hj⟩ := Plan.final_exists _ m.available
  exact (hq.signal_le hj).trans (width_le next hj.1)

end Tree
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
