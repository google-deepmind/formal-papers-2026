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

public import Papers.quantum_learning_and_measurement.PaperAuditPooledConstants

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# What each additional query can change
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
variable {Z : Type} [Fintype Z] {P Q : Mat Z} {α u s t : ℝ}
variable [DecidableEq Z]

/-- `charge` is given by `high k • (1:Mat Z) - (high k-low k) • P`. -/
def charge (P : Mat Z) (k : ℕ) :=
  high k • (1:Mat Z) - (high k-low k) • P

/-- `readout` is given by `score • (1:Mat Z) + (1-score) • Q`. -/
def readout (Q : Mat Z) := score • (1:Mat Z) + (1-score) • Q

lemma broad (k : ℕ) : low k ≤ high k :=
  (stage k).2.1.trans (stage k).2.2.1

lemma charge_bounds (hp : Projector P) (k : ℕ) :
    (0.9898:ℝ) • (1:Mat Z) ≤ charge P k ∧ charge P k ≤ high k • (1:Mat Z) := by
  have hl := sub_nonneg.mpr (stage k).1
  have hh := sub_nonneg.mpr (broad k)
  refine ⟨Matrix.le_iff.mpr ?_,sub_le_self _ (hp.psd.smul hh).nonneg⟩
  have hi := ((show (1 : Mat Z).PosSemidef from Matrix.PosSemidef.one).smul hl).add
      (hp.compl.psd.smul hh)
  rw [show charge P k - (0.9898:ℝ) • (1:Mat Z) =
      (low k-0.9898) • (1:Mat Z) + (high k-low k) • (1-P) by
    simp only [charge,smul_sub,sub_smul]; abel]
  exact hi

theorem next_charge (hp : Projector P) (hq : Projector Q) (ha : P * Q * P = (a ^ 2) • P)
    (k : ℕ) : clean • charge Q (k+1) ≤ charge P k := by
  have he := Matrix.le_iff.mp (compare hp hq ha (query_check k))
  apply Matrix.le_iff.mpr
  rw [show charge P k - clean • charge Q (k+1) = price (high k-clean*high (k+1))
    (clean*(high (k+1)-low (k+1))) Q - (high k-low k) • P by
      rw [charge,charge,price,smul_sub,smul_smul,smul_smul,sub_smul (high k) (clean*_)]
      abel]
  exact he

theorem final_charge (hp : Projector P) (hq : Projector Q)
    (ha : P * Q * P = (1 / 4 : ℝ) • P) (k : ℕ) : readout Q ≤ charge P k := by
  by_cases hk : k < 4
  · have he := Matrix.le_iff.mp (compare hp hq ha (read_check k hk))
    apply Matrix.le_iff.mpr
    rw [show charge P k - readout Q = price (high k-score) (score-1) Q -
      (high k-low k) • P by
        simp only [charge,readout,price,sub_smul,one_smul]
        abel]
    exact he
  obtain ⟨hl,hh⟩ := tail k (le_of_not_gt hk)
  rw [charge,hl,hh,sub_self,zero_smul,sub_zero,one_smul]
  apply Matrix.le_iff.mpr
  rw [show (1:Mat Z) - readout Q = (1-score) • (1-Q) by
        simp only [readout,smul_sub,sub_smul,one_smul]
        abel]
  exact hq.compl.psd.smul (show 0 ≤ 1-score by norm_num [score])

end QuantumLearning.GateTetra.Pooled
end

end Papers.quantum_learning_and_measurement
