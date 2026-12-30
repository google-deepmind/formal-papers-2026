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

public import Papers.quantum_learning_and_measurement.ResetBridgeEnter

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact optimal information with compulsory resets

Independent blocks give the reverse inequality without assuming that
the unconstrained many-copy tester supremum is attained.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}

open QuantumLearning.StopBridge
open scoped Kronecker
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → Mat n} {A : E →L[ℝ] Mat n} {v : E}
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]
variable {L : Set (List ℕ)} {l : List ℕ} {P : Ω → E → ℝ}


lemma multiply_cost (c : ℝ) (u : ℕ → ℝ) (l : List ℕ) :
    c * Declared.cost u l = Declared.cost (fun i => c*u i) l := by
  induction l with
  | nil => simp [Declared.cost]
  | cons i l ih =>
    simp only [Declared.cost,List.map_cons,List.sum_cons,mul_add] at ih ⊢
    rw [ih]

omit [NormedSpace ℝ E] in
theorem run_exists (hv : traceless V) (f : E → Mat n) (l : List ℕ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ), Run (tests V f) l P := by
  induction l with
  | nil => exact ⟨_,_,_,Run.empty⟩
  | cons m l ih =>
    obtain ⟨Ω,_,P,hp⟩ := ih
    obtain ⟨_,k,H,hh,ht,_⟩ := jointValues_nonempty hv m (f 0) (f 0)
    exact ⟨_,_,_,Run.cons (m := m) (Q := outcomes H f) ⟨H,hh,ht,rfl⟩ hp⟩

theorem Surface.cost_lower (h : Surface V f A) (l : List ℕ) {z : ℝ}
    (hz : ∀ {Ω : Type} [Fintype Ω] {P : Ω → E → ℝ}, Run (tests V f) l P → earned P v ≤ z) :
    Declared.cost (allInfo V f A v) l ≤ z := by
  induction l generalizing z with
  | nil => simpa [Declared.cost,empty_earned] using hz .empty
  | cons m l ih =>
    change jAll V m (f 0) (A v) + Declared.cost (allInfo V f A v) l ≤ z
    rw [← le_sub_iff_add_le]
    apply jAll_le h.proper
    intro k H hh ht
    rw [← h.outcome_info hh]
    apply le_sub_iff_add_le.mpr
    rw [← le_sub_iff_add_le']
    apply ih
    intro Ω inst P hp
    have hq : tests V f m (Fin k) (outcomes H f) := ⟨H,hh,ht,rfl⟩
    have he := hz (Run.cons hq hp)
    rwa [independent_info (h.test hq) (h.fixed hp),← le_sub_iff_add_le'] at he

theorem Surface.archive_nonempty (h : Surface V f A) (hl : Schedules M L) (v : E) :
    (archiveValues V f L v).Nonempty := by
  obtain ⟨l,hs⟩ := hl.nonempty
  obtain ⟨Ω,_,P,hp⟩ := run_exists h.proper f l
  exact ⟨_,Ω,_,P,hp.laboratory h.valid hs,rfl⟩

theorem Surface.info_eq (h : Surface V f A) (hl : Schedules M L) (v : E) :
    optimum V f L v = best L (allInfo V f A v) := by
  have hu := upper h hl v
  refine le_antisymm (csSup_le (h.archive_nonempty hl v) (fun _ hx => hu hx)) ?_
  obtain ⟨l,hs,he⟩ := (greatest hl (allInfo V f A v)).1
  rw [← he]
  refine h.cost_lower l ?_
  intro Ω inst P hp
  exact le_csSup ⟨_,hu⟩ ⟨Ω,inst,P,hp.laboratory h.valid hs,rfl⟩

theorem Surface.optimal_bound (h : Surface V f A) (hl : Schedules M L) (v : E) :
    best L (two V f A v) ≤ optimum V f L v ∧
    optimum V f L v ≤ 10 * best L (two V f A v) := by
  rw [h.info_eq hl v]
  constructor
  · obtain ⟨l,hs,he⟩ := (greatest hl (two V f A v)).1
    rw [← he]
    refine le_trans ?_ (cost_upper hl hs _)
    exact List.sum_le_sum fun i hi => (h.ten v (hl.positive _ hs i hi)).1
  · obtain ⟨l,hs,he⟩ := (greatest hl (allInfo V f A v)).1
    rw [← he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (cost_upper hl hs _) (by norm_num))
    rw [multiply_cost]
    exact List.sum_le_sum fun i hi => (h.ten v (hl.positive _ hs i hi)).2

end Precision
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
