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

public import Papers.quantum_learning_and_measurement.GatePairBalance
public import Papers.quantum_learning_and_measurement.GatePairInstrument

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Optimal binary decision and feasible classical posteriors

The signed return is correct mass minus incorrect mass, including
priors. A pair of terminal measurement operators achieves the upper
bound. No division by a branch probability is used.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

namespace Gram

/-- `payoff` is given by `((P false).a - (P false).b) + ((P true).b - (P true).a)`. -/
def payoff (P : Bool → Gram) := ((P false).a - (P false).b) + ((P true).b - (P true).a)

theorem Relaxed.payoff_le {G : Gram} {P : Bool → Gram} (h : G.Relaxed P) :
    payoff P ≤ G.score 1 := by
  have h' := h.contrast zero_le_one le_rfl
  rw [Fintype.sum_bool,add_comm] at h'
  exact (add_le_add ((le_abs_self _).trans (P false).gap_le)
    ((le_abs_self _).trans ((abs_sub_comm ..).le.trans (P true).gap_le))).trans h'

theorem optimal (G : Gram) :
    IsGreatest {v | ∃ P : Bool → Gram, G.Operation P ∧ v = payoff P} (G.score 1) := by
  constructor
  · obtain ⟨P,Q,h,_,_,he,_⟩ := G.balanced
    exact ⟨_,h.bool.operation,he.symm⟩
  · rintro _ ⟨P,h,rfl⟩
    exact h.relaxed.payoff_le

/-- `classical` is given by `⟨a,b,Real.sqrt (a*b),ha,hb,Real.sqrt_nonneg _,(Real.sq_sqrt
(mul_nonneg ha hb)).le⟩`. -/
def classical (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Gram :=
  ⟨a,b,Real.sqrt (a*b),ha,hb,Real.sqrt_nonneg _,(Real.sq_sqrt (mul_nonneg ha hb)).le⟩

theorem posteriors {r : Type} [Fintype r] [Nonempty r] (G : Gram) (a b : r → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (∃ P : r → Gram, G.Operation P ∧ (∀ i, (P i).a = a i) ∧ (∀ i, (P i).b = b i)) ↔
      G.a = ∑ i, a i ∧ G.b = ∑ i, b i ∧ G.c ≤ ∑ i, Real.sqrt (a i*b i) := by
  constructor
  · rintro ⟨P,h,h1,h2⟩
    have hh := h.relaxed
    refine ⟨hh.left.trans (Finset.sum_congr rfl fun i _ => h1 i),
      hh.right.trans (Finset.sum_congr rfl fun i _ => h2 i),
      hh.cross.trans (Finset.sum_le_sum fun i _ => ?_)⟩
    rw [← h1,← h2]
    exact ((P i).to_keep false).cross
  · rintro ⟨h1,h2,h3⟩
    have h : G.Relaxed (fun i => classical (a i) (b i) (ha i) (hb i)) := ⟨h1,h2,h3⟩
    obtain ⟨P,hP,hp⟩ := h.exact_split
    exact ⟨P,hP.operation,fun i => (hp i).left,fun i => (hp i).right⟩

end Gram

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
