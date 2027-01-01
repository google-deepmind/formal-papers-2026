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

public import Papers.quantum_learning_and_measurement.GatePairInput

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single-slot effect for the surviving part of any positive tester

The contraction is constructed on all complex matrices. Its pairing
with a channel is fixed by total normalization and the invariance of
earlier endings. No causal order is imposed on the individual effects.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

variable {L : ℕ} {n m : Fin L → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Fintype (m i)]
    {U : ∀ i, Gate (n i)} {T : ∀ t, Mat (Prefix n t)}
    {B : ∀ t, Matrix (m t) (Prefix n t) ℂ} {allowed : Fin L → Prop}
variable {X : ∀ i, Mat (Site n i)} {j t : Fin L}

omit [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] in
theorem update_inside (h : j ≤ t) (A : Mat (Site n j)) :
    product (Function.update X j A) t =
      Stream.slot (fun i : Finset.Iic t => X i) ⟨j,Finset.mem_Iic.mpr h⟩ A := by
  unfold product Stream.slot
  apply congrArg Stream.tensor
  funext i
  rcases i with ⟨i,hi⟩
  by_cases he : i = j
  · subst i; rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne he,Function.update_of_ne (by exact mt (congrArg Subtype.val) he)]

omit [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] in
theorem update_after (h : ¬ j ≤ t) (A : Mat (Site n j)) :
    product (Function.update X j A) t = product X t := by
  unfold product
  apply congrArg Stream.tensor
  funext i
  have hi : i.val < j := (Finset.mem_Iic.mp i.property).trans_lt (lt_of_not_ge h)
  rw [Function.update_of_ne hi.ne]

omit [∀ i, DecidableEq (n i)] in
theorem marginal_term (hT : (T t).PosSemidef) (hx : ∀ i, (X i).PosSemidef) (j : Fin L) :
    ∃ F : Mat (Site n j), F.PosSemidef ∧ ∀ A : Mat (Site n j),
      (F*A).trace =
        if j ≤ t then (T t * product (Function.update X j A) t).trace else 0 := by
  classical
  by_cases h : j ≤ t
  · let j' : Finset.Iic t := ⟨j,Finset.mem_Iic.mpr h⟩
    let Y := fun i : Finset.Iic t => X i
    obtain ⟨F,hf,he⟩ := Metrology.pull_effect hT (Stream.slot Y j')
      (Stream.slot_add Y j') (Stream.slot_smul_real Y j')
      (fun A => (Stream.slot_adj_of_hermitian (X := Y)
        (fun i => (hx i).isHermitian) j' A).symm)
      (fun _ ha => Stream.slot_psd (fun i => hx i) ha)
    refine ⟨F,hf,fun A => ?_⟩
    rw [ite_eq_left h,update_inside h]
    apply Complex.ext
    · exact he A
    · have hi := he (Complex.I • A)
      rw [rp, rp, Stream.slot_smul, Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul,
        smul_eq_mul,smul_eq_mul,Complex.I_mul_re,Complex.I_mul_re,neg_inj] at hi
      exact hi
  · exact ⟨0,PosSemidef.zero,fun A => by rw [Matrix.zero_mul,trace_zero,ite_eq_right h]⟩

/-- `reach` is given by `∑ t, if j ≤ t then (T t * product X t).trace else 0`. -/
def reach (T : ∀ t, Mat (Prefix n t)) (X : ∀ i, Mat (Site n i)) (j : Fin L) :=
  ∑ t, if j ≤ t then (T t * product X t).trace else 0

theorem Test.marginal (h : Test allowed T) (hx : ∀ i, (X i).PosSemidef) (j : Fin L) :
    ∃ F : Mat (Site n j), F.PosSemidef ∧ ∀ A : Mat (Site n j),
      (F*A).trace = reach T (Function.update X j A) j := by
  choose F hf he using fun t => marginal_term (h.positive t) hx j
  refine ⟨∑ t, F t, posSemidef_sum _ (fun t _ => hf t), fun A => ?_⟩
  rw [Matrix.sum_mul, trace_sum]
  exact Finset.sum_congr rfl fun t _ => he t A

theorem Test.reach_update (h : Test allowed T) (hx : ∀ i, Channel (X i))
    {A : Mat (Site n j)} (ha : Channel A) :
    reach T (Function.update X j A) j = reach T X j := by
  let Y := Function.update X j A
  have hy (i) : Channel (Y i) := by
    unfold Y
    by_cases he : i = j
    · subst i; rwa [Function.update_self]
    · rw [Function.update_of_ne he]; exact hx i
  apply sub_eq_zero.mp
  calc
    _ = ∑ t, ((T t * product Y t).trace - (T t * product X t).trace) := by
      rw [reach, reach, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases he : j ≤ t
      · rw [ite_eq_left he, ite_eq_left he]
      · rw [ite_eq_right he, ite_eq_right he]
        unfold Y
        rw [update_after he,sub_self,sub_self]
    _ = 0 := by rw [Finset.sum_sub_distrib, h.normalized Y hy, h.normalized X hx, sub_self]

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
