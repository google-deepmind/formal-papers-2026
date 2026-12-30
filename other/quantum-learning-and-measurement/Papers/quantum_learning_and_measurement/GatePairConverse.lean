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

public import Papers.quantum_learning_and_measurement.GatePairAdvance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Positive tester for every feasible Gram path

The induction preserves an exact mass equation for every independent
channel assignment. A final forced stop makes the residual mass zero
even when the set of allowed endings omits a terminal segment.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

variable {L : ℕ} {n : Fin L → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {U : ∀ i, Gate (n i)} {I : Finset (Fin L)} {j : Fin L} {allowed : Fin L → Prop}
variable [∀ i, Nonempty (n i)] {p : Plan (angles U) allowed}

/-- `Accumulated` has type `Prop` in positive tester for every feasible Gram path. -/
def Accumulated (U : ∀ i, Gate (n i)) (p : Plan (angles U) allowed)
    (I : Finset (Fin L)) (G : Gram) : Prop :=
  ∃ (T : ∀ t, Mat (Prefix n t)) (R : Mat (Basis n I)),
    (∀ t ∈ I, Implements (signal U (Finset.Iic t)) (p.stop t) (T t) ∧
      (¬ allowed t → T t = 0)) ∧ Implements (signal U I) G R ∧
    ∀ X : ∀ i, Mat (Site n i), (∀ i, Channel (X i)) →
      (∑ t ∈ I, (T t * product X t).trace) + (R * data X I).trace = 1 ∧
      ((∀ i ∉ I, ¬ allowed i) → (R * data X I).trace = 0)

theorem no_empty_plan (p : Plan (angles U) allowed) : ¬ (∀ i, ¬ allowed i) := by
  intro h
  have he := p.first.symm.trans (p.exhausted 0 (fun i _ => h i))
  exact one_ne_zero (show (1 : ℝ) = 0 from congrArg Gram.a he)

theorem Accumulated.initial (p : Plan (angles U) allowed) :
    Accumulated U p ∅ Gram.fresh := by
  obtain ⟨R,hR,hr⟩ := start U
  refine ⟨fun _ => 0,R,by simp,hR,fun X _ => ⟨by simp [hr],?_⟩⟩
  intro h
  exact (no_empty_plan p (fun i => h i (Finset.notMem_empty _))).elim

theorem Accumulated.next (M : Circuit U p) (j : Fin L)
    (h : Accumulated U p (past j.castSucc) (p.live j.castSucc)) :
    Accumulated U p (Finset.Iic j) (p.live j.succ) := by
  obtain ⟨T,R,hT,hR,ht⟩ := h
  obtain ⟨A,B,ha,hb,hf,hh,hm⟩ :=
    hR.advance (M.realizes j) (not_past j) (past_insert j)
  let E := Function.update T j A
  have ej : E j = A := Function.update_self ..
  have ei (i : Fin L) (hi : i ∈ past j.castSucc) : E i = T i :=
    Function.update_of_ne (ne_of_mem_of_not_mem hi (not_past j)) _ _
  refine ⟨E,B,?_,hb,fun X hx => ?_⟩
  · intro t h
    rw [← past_insert] at h
    rcases Finset.mem_insert.mp h with rfl | hi
    · rw [ej]
      exact ⟨ha,fun h => hf (M.forbidden _ h)⟩
    · rw [ei t hi]
      exact hT t hi
  · obtain ⟨h1,h0⟩ := ht X hx
    have mass := hm X hx
    constructor
    · have es : (∑ i ∈ Finset.Iic j, (E i * product X i).trace) =
          (A * data X (Finset.Iic j)).trace +
            ∑ i ∈ past j.castSucc, (T i * product X i).trace := by
        conv_lhs => rw [← past_insert, Finset.sum_insert (not_past j),ej]
        exact congrArg (_ + ·) (Finset.sum_congr rfl fun i hi => by rw [ei i hi])
      rw [es,add_comm (A * _).trace,add_assoc,mass,h1]
    · intro h
      by_cases hj : allowed j
      · have hj' : Final allowed j := ⟨hj,fun i hi => h i (by simpa using hi)⟩
        rw [hh (M.force j hj'),Matrix.zero_mul,trace_zero]
      · have hz := h0 (by
          intro i hi
          by_cases he : i = j
          · exact he.symm ▸ hj
          · exact h i (by
              rw [← past_insert,Finset.mem_insert]
              exact not_or.mpr ⟨he,hi⟩))
        rw [hf (M.forbidden j hj),Matrix.zero_mul,trace_zero,zero_add,hz] at mass
        exact mass

theorem Circuit.normalized (M : Circuit U p) :
    ∃ T : ∀ t, Mat (Prefix n t), Test allowed T ∧
      ∀ t, Implements (signal U (Finset.Iic t)) (p.stop t) (T t) := by
  have aux (k : Fin (L+1)) : Accumulated U p (past k) (p.live k) := by
    induction k using Fin.induction with
    | zero => rw [past_zero,p.first]; exact Accumulated.initial p
    | succ j ih => rw [past_succ]; exact ih.next M j
  have h := aux (Fin.last L)
  rw [past_last] at h
  obtain ⟨T,R,hT,_,ht⟩ := h
  have hi (t) := hT t (Finset.mem_univ _)
  refine ⟨T,⟨fun t => (hi t).1.positive,?_,fun t => (hi t).2⟩,fun t => (hi t).1⟩
  intro X hx
  obtain ⟨h1,h0⟩ := ht X hx
  rwa [h0 (by simp),add_zero] at h1

theorem Plan.tester (p : Plan (angles U) allowed) :
    ∃ T : ∀ t, Mat (Prefix n t), Test allowed T ∧
      ∀ t, Implements (signal U (Finset.Iic t)) (p.stop t) (T t) :=
  p.realizable.elim fun M => M.normalized

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
