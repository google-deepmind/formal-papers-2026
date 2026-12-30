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

public import Papers.quantum_learning_and_measurement.RetryMatched
public import Papers.quantum_learning_and_measurement.PaperAuditPooledNormalization

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # What can a better sequential circuit gain at the same budget?

The upper endpoint follows from normalization. At the lower endpoint
one needs the pooled converse, which also permits fault information.
-/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate

open scoped Kronecker


open Pooled
variable {J : Type} [Fintype J] {n q : ℕ} {p : Law n}

theorem pass_normalized (h : Run q p) (m : ℕ) :
    within p m ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨nonnegative (from_lab h) m,?_⟩
  refine le_trans ?_ (probabilities h).2.2.le
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun x _ => ?_
  dsimp
  split
  · simp
  · simpa using (probabilities h).1 j x

theorem sequential_interval (F : Substitution n J) (hn : n = 1000000) :
    ∃ r : Law n, Run 2010000 r ∧ implements F (readList admissible242 n 10000) r ∧
      49999/50000 < within r 100 ∧
      (∀ q p, Run (n:=n) q p → q ≤ 2010000 → within p 100 - within r 100 < 1/50000) ∧
      (∀ q p, Run (n:=n) q p → q ≤ 2001000 → 98664/100000 < within r 100 - within p 100) := by
  obtain ⟨r,hr,he,hs⟩ := million_witness F hn
  rw [show 2*n+10000 = 2010000 by omega] at hr
  refine ⟨r,hr,he,hs,?_,?_⟩
  · intro a v hv _
    linarith [(pass_normalized hv 100).2]
  · intro a v hv ha
    have h := (Pooled.finite (from_lab hv) hn.ge).2 (by omega)
    linarith only [h,hs]

end QuantumLearning.GateTetra.Retry

end

end Papers.quantum_learning_and_measurement
