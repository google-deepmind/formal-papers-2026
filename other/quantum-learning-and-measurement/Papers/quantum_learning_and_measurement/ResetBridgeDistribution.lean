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

public import Papers.quantum_learning_and_measurement.ResetBridgeLab

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Laws on allowed stopping times

Durations use zero-based call indices. The amount reaching a call is
the tail of the law before that call, without any grouping of angles.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

variable {L : ℕ} {m : Menu}


/-- `tailMass` is given by `∑ i ∈ (past k)ᶜ, q i`. -/
def tailMass (q : Fin L → ℝ) (k : Fin (L + 1)) := ∑ i ∈ (past k)ᶜ, q i

lemma tail_past (q : Fin L → ℝ) (k : Fin (L + 1)) :
    (∑ i ∈ past k, q i) + tailMass q k = ∑ i, q i :=
  Finset.sum_add_sum_compl _ _

lemma tailMass_last (q : Fin L → ℝ) : tailMass q (Fin.last L) = 0 := by
  simp [tailMass,past_last]

lemma tail_first (q : Fin L → ℝ) : tailMass q 0 = ∑ i, q i := by
  simp [tailMass,past_zero]

lemma sum_past_succ (q : Fin L → ℝ) (i : Fin L) :
    ∑ j ∈ past i.succ, q j = (∑ j ∈ past i.castSucc, q j) + q i := by
  rw [past_succ,← past_insert,Finset.sum_insert (not_past _),add_comm]

lemma tail_next (q : Fin L → ℝ) (i : Fin L) :
    tailMass q i.castSucc = q i + tailMass q i.succ := by
  have h := (tail_past q i.succ).trans (tail_past q i.castSucc).symm
  rw [sum_past_succ,add_assoc,add_right_inj] at h
  exact h.symm

lemma tail_antitone {q : Fin L → ℝ} (hq : ∀ i, 0 ≤ q i) : Antitone (tailMass q) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (compl_le_compl (show past i ⊆ past j from fun k hk =>
      mem_past.mpr ((mem_past.mp hk).trans_le hij))) (fun k _ _ => hq k)

lemma cross_sum (q f : Fin L → ℝ) :
    (∑ i, f i * tailMass q i.castSucc) =
      ∑ j, q j * ∑ i ∈ past j.succ, f i := by
  simp only [tailMass,Finset.mul_sum]
  have ht (i : Fin L) : (past i.castSucc)ᶜ = Finset.univ.filter (fun j => i ≤ j) := by
    ext j
    simp [mem_past]
  have hs (j : Fin L) : past j.succ = Finset.univ.filter (fun i => i ≤ j) := by
    ext i
    simp [mem_past]
  simp only [ht,hs,Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]

namespace Menu

/-- `Law` is given by `(∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧ ∀ i, ¬ m.allowed i → q i = 0`. -/
def Law (m : Menu) (q : Fin m.L → ℝ) : Prop :=
  (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧ ∀ i, ¬ m.allowed i → q i = 0

/-- `signal` is given by `∑ i, (m.γ i).θ * Real.sqrt (tailMass q i.castSucc)`. -/
def signal (m : Menu) (q : Fin m.L → ℝ) : ℝ :=
  ∑ i, (m.γ i).θ * Real.sqrt (tailMass q i.castSucc)

/-- `objective` is given by `m.signal q ^ 2 + ∑ i, q i * K i`. -/
def objective (m : Menu) (K q : Fin m.L → ℝ) : ℝ :=
  m.signal q ^ 2 + ∑ i, q i * K i

/-- `best` is given by `sSup (m.objective K '' {q | m.Law q})`. -/
def best (m : Menu) (K : Fin m.L → ℝ) : ℝ :=
  sSup (m.objective K '' {q | m.Law q})

variable {q : Fin m.L → ℝ}

theorem Law.tail (h : m.Law q) (k : Fin (m.L + 1)) : 0 ≤ tailMass q k :=
  Finset.sum_nonneg fun i _ => h.1 i

theorem Law.le (h : m.Law q) (i : Fin m.L) : q i ≤ 1 :=
  (Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)).trans_eq h.2.1

theorem Law.unit (h : m.Law q) : tailMass q 0 = 1 := (tail_first _).trans h.2.1

theorem Law.at_most (h : m.Law q) (k : Fin (m.L + 1)) : tailMass q k ≤ 1 :=
  (tail_antitone h.1 (Fin.zero_le _)).trans_eq h.unit

theorem signal_nonneg (m : Menu) (q : Fin m.L → ℝ) : 0 ≤ m.signal q :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Angle.nonneg _) (Real.sqrt_nonneg _)

/-- `point` is given by `if j = i then 1 else 0`. -/
def point (m : Menu) (i : Fin m.L) (j : Fin m.L) : ℝ := if j = i then 1 else 0

theorem point_law {i : Fin m.L} (hi : m.allowed i) : m.Law (m.point i) := by
  refine ⟨fun j => by unfold point;split <;> norm_num,by simp [point],?_⟩
  exact fun j hj => ite_eq_right fun (h : j = i) => hj (h.symm ▸ hi)

theorem point_signal (m : Menu) (i : Fin m.L) : m.signal (m.point i) = width m.γ i.succ := by
  have he (j : Fin m.L) :
      tailMass (m.point i) j.castSucc = if j ∈ past i.succ then 1 else 0 := by
    simp [tailMass,point,mem_past]
  rw [signal,width]
  calc
    _ = ∑ j, if j ∈ past i.succ then (m.γ j).θ else 0 := by
      exact Finset.sum_congr rfl fun j _ => by rw [he];split <;> simp
    _ = _ := by rw [← Finset.sum_filter];simp

theorem compact (m : Menu) : IsCompact {q | m.Law q} := by
  let A := {q : Fin m.L → ℝ | ∀ i, q i ∈ Set.Icc (0:ℝ) 1}
  have ha : IsCompact A := isCompact_pi_infinite fun _ => isCompact_Icc
  refine ha.of_isClosed_subset ?_ fun q h i => ⟨h.1 i,Law.le h i⟩
  unfold Law
  exact (closed_all fun i => isClosed_le continuous_const (continuous_apply i)).inter
    ((isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const).inter
      (closed_all fun i => closed_imp (isClosed_eq (continuous_apply i) continuous_const)))

theorem attains (m : Menu) (K : Fin m.L → ℝ) :
    IsGreatest (m.objective K '' {q | m.Law q}) (m.best K) := by
  have hx : Continuous (m.objective K) := by
    unfold objective signal tailMass
    fun_prop
  obtain ⟨i,hi⟩ := m.available
  exact (m.compact.image hx).isGreatest_sSup ⟨_,_,point_law hi,rfl⟩

end Menu

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
