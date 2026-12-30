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

public import Papers.quantum_learning_and_measurement.RetryOperational

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # The budget comparison under the single definition Pooled.Run

Test n uniformly selected rotations, one hidden label per address. Allow
100 mistakes per million labels. The upper bound includes fault reports.
The matching protocol for a slightly larger budget is written in a
language with no access to these reports or to hidden Kraus indices.
-/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate

open scoped Kronecker

open Pooled Filter Topology
variable {n : ℕ} {J : Type} [Fintype J]

/-- `implements` is given by `∀ z f, pay p z f = (1/4:ℝ)^n * Circuit.val F noise z C seed f`. -/
def implements (F : Substitution n J) (C : Circuit n (Answers n)) (p : Law n) : Prop :=
  ∀ z f, pay p z f = (1/4:ℝ)^n * Circuit.val F noise z C seed f

theorem million_witness (F : Substitution n J) (hn : n = 1000000) :
    ∃ p : Law n, Run (2*n+10000) p ∧
      implements F (readList admissible242 n 10000) p ∧
      49999/50000 < within p 100 := by
  obtain ⟨p,hp,he⟩ := implement F _ (read_fits admissible242 n 10000)
  refine ⟨p,hp,he,?_⟩
  rw [within_eq,← prior_total n (49999/50000)]
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro z _
  rw [he]
  exact mul_lt_mul_of_pos_left (million_program F z hn) (pow_pos (by norm_num) _)

/-- An increase of one half of one percent in the hard budget. The same
independent fault probability and score are used on both sides. -/
theorem million_comparison (F : Substitution n J) (hn : n = 1000000) :
    (∀ q : ℕ, ∀ p : Law n, Run q p → q ≤ 2000000 → within p 100 < 1/12000) ∧
    Circuit.fits emptyHold (readList admissible242 n 10000) (2*n+10000) ∧
    (∀ z, 49999/50000 < passAt F z admissible242 100 10000) ∧
    ∃ p : Law n, Run (2*n+10000) p ∧
      implements F (readList admissible242 n 10000) p ∧ 49999/50000 < within p 100 :=
  ⟨fun q p h hq => by
      have H := accuracy h (show q ≤ 2*n by omega)
      rw [show n/10000 = 100 by omega] at H
      exact H.trans_lt (by norm_num),read_fits admissible242 n 10000,fun z => million_program F z
          hn,
    million_witness F hn⟩

theorem general_comparison (F : Substitution n J) :
    (∀ q : ℕ, ∀ p : Law n, Run q p → q ≤ 2*n →
      within p (n/10000) ≤ (0.9101:ℝ)^(n/10000)) ∧
    1000*(2*n+extra n) ≤ 1003*(2*n) ∧
    Circuit.fits emptyHold (readList admissible186 n (extra n)) (2*n+extra n) ∧
    (∀ z, 1 - passAt F z admissible186 (n/10000) (extra n) ≤ risk n) ∧
    ∃ p : Law n, Run (2*n+extra n) p ∧ 1-risk n ≤ within p (n/10000) :=
  ⟨fun _ _ h => accuracy h,extra_cost n,read_fits _ _ _,every_length F,
    implement_atLeast F _ (read_fits admissible186 n (extra n)) _ _
      (fun z => sub_le_comm.mp (every_length F z))⟩

theorem limit_one (F : ∀ n, Substitution n J) (z : ∀ n, Answers n) :
    Tendsto (fun n => passAt (F n) (z n) admissible186 (n/10000) (extra n)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))).sub risk_vanishes
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n => sub_le_comm.mp (every_length (F n) (z n)))
    (fun n => (pass_unit _ _ _ _ _).2)

theorem limit_zero (p : ∀ n, Law n) (q : ℕ → ℕ)
    (hp : ∀ n, Run (q n) (p n)) (hq : ∀ n, q n ≤ 2 * n) :
    Tendsto (fun n => within (p n) (n/10000)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (geometric (by norm_num : (0:ℝ) ≤ 0.9101) (by norm_num))
    (fun n => nonnegative (from_lab (hp n)) _) (fun n => accuracy (hp n) (hq n))

end QuantumLearning.GateTetra.Retry

end

end Papers.quantum_learning_and_measurement
