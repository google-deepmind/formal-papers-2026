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

public import Papers.quantum_learning_and_measurement.GatePairFactor
public import Papers.quantum_learning_and_measurement.GatePairScore

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Deterministic endings in the stopping recursion

A declaration forces the unbroken pair at its chosen duration and
zero states elsewhere. This is also an explicit feasible path.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

variable {L : ℕ} {γ : Fin L → Angle} {allowed : Fin L → Prop} {t : Fin L}

/-- `Only` is given by `∀ i, i ≠ t → P i = 0`. -/
def Only (P : Fin L → Gram) (t : Fin L) := ∀ i, i ≠ t → P i = 0

/-- `Restrict` is given by `declared = true → ∃ t, allowed t ∧ Only P t`. -/
def Restrict (declared : Bool) (allowed : Fin L → Prop) (P : Fin L → Gram) :=
  declared = true → ∃ t, allowed t ∧ Only P t

/-- `declare` in deterministic endings in the stopping recursion. -/
def declare (γ : Fin L → Angle) (ht : allowed t) : Plan γ allowed where
  live k := if k ≤ t.castSucc then unbroken γ k else 0
  stop i := if i = t then unbroken γ i.succ else 0
  first := by rw [ite_eq_left (Fin.zero_le _),unbroken_first]
  last := ite_eq_right (not_le_of_gt (Fin.castSucc_lt_last _))
  split i := by
    simp only [Fin.castSucc_le_castSucc_iff,Fin.succ_le_castSucc_iff]
    rcases lt_trichotomy i t with h|h|h
    · rw [ite_eq_left h.le,ite_eq_right h.ne,ite_eq_left h,unbroken_step]
      exact zero_split _
    · subst i
      rw [ite_eq_left le_rfl,ite_eq_left rfl,ite_eq_right (lt_irrefl _),unbroken_step]
      exact split_zero _
    · rw [ite_eq_right h.not_ge,ite_eq_right h.ne',ite_eq_right h.not_gt,zero_step]
      exact split_zero _
  forbidden i hi := ite_eq_right (fun (he : i = t) => hi (he.symm ▸ ht))

theorem declared_only (γ : Fin L → Angle) (ht : allowed t) :
    Only (declare γ ht).stop t := fun _ hi => ite_eq_right hi

theorem declared_restrict (γ : Fin L → Angle) (ht : allowed t) (d : Bool) :
    Restrict d allowed (declare γ ht).stop := fun _ => ⟨t,ht,declared_only γ ht⟩

theorem Restrict.pre {P Q : Fin L → Gram} {d : Bool}
    (h : Restrict d allowed P) (he : ∀ i, (Q i).Covers (P i)) :
    Restrict d allowed Q := by
  intro hd
  obtain ⟨j,hj,hp⟩ := h hd
  refine ⟨j,hj,fun i hi => ?_⟩
  have h' := he i
  rw [hp i hi] at h'
  exact h'.zero

namespace Plan

theorem before (p : Plan γ allowed) (h : Only p.stop t) {k : Fin (L + 1)}
    (hk : k ≤ t.castSucc) : p.live k = unbroken γ k := by
  induction k using Fin.induction with
  | zero => rw [p.first,unbroken_first]
  | succ j ih =>
    have hj := Fin.succ_le_castSucc_iff.mp hk
    rw [← (p.split j).no_left (h j hj.ne),
      ih (Fin.castSucc_le_castSucc_iff.mpr hj.le),unbroken_step]

theorem chosen (p : Plan γ allowed) (h : Only p.stop t) :
    p.stop t = unbroken γ t.succ := by
  have hs := p.split t
  rw [p.before h le_rfl,unbroken_step] at hs
  obtain ⟨ea,eb⟩ := p.probabilities
  rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _) (fun j _ hj => congrArg Gram.a
    (h j hj))] at ea
  rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _) (fun j _ hj => congrArg Gram.b
    (h j hj))] at eb
  have ha : 1 = (p.stop t).a + (p.live t.succ).a := hs.left
  have hb : 1 = (p.stop t).b + (p.live t.succ).b := hs.right
  exact (hs.no_right (Gram.zero_of_diag (by linarith) (by linarith))).symm

theorem declared_score (p : Plan γ allowed) (h : Only p.stop t)
    (G : Gram) (k : Fin L → ℝ) :
    (∑ i, (G.schur (p.stop i)).score (k i)) = G.score (factor γ t * k t) := by
  rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _) (fun j _ hj => by
        rw [h j hj,Gram.schur_zero,Gram.score_zero]),p.chosen h]
  have hm : (G.schur (unbroken γ t.succ)).mass = G.mass :=
    congrArg₂ (· + ·) (mul_one _) (mul_one _)
  rw [Gram.score,Gram.score,hm]
  change Real.sqrt (G.mass^2 - (2*k t*(G.c*factor γ t))^2) = _
  ring_nf

end Plan

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
