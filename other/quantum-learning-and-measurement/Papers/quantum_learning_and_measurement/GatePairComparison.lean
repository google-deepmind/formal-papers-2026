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

public import Papers.quantum_learning_and_measurement.GatePairMarginal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A causal Gram path simulates the output pairs of any positive test

Hybrid k uses plus on the first k slots and minus elsewhere. A change
at slot j leaves earlier endings unchanged. On the surviving sum the
change is governed by one contracted effect of mass b, so the overlap
of the adjacent hybrids is at least b times the one-use cosine.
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

theorem same_other (U : ∀ i, Gate (n i)) {i j : Fin L} (h : i ≠ j) :
    mode U j.succ i = mode U j.castSucc i := by
  simp only [mode,Fin.castSucc_lt_castSucc_iff,Fin.castSucc_lt_succ_iff,le_iff_lt_or_eq,h,
    or_false]

theorem next_choi (U : ∀ i, Gate (n i)) (j : Fin L) :
    (fun i => choiOp (mode U j.succ i)) =
      Function.update (fun i => choiOp (mode U j.castSucc i)) j (choiOp (U j).plus) := by
  funext i
  by_cases h : i = j
  · subst i
    rw [Function.update_self,mode,ite_eq_left Fin.castSucc_lt_succ]
  · rw [Function.update_of_ne h,same_other U h]

theorem next_dyad (U : ∀ i, Gate (n i)) (j : Fin L) :
    (fun i => dyad (mode U j.castSucc i) (mode U j.succ i)) =
      Function.update (fun i => choiOp (mode U j.castSucc i)) j (dyad (U j).minus (U j).plus) := by
  funext i
  by_cases h : i = j
  · subst i
    rw [Function.update_self,mode,mode,ite_eq_left Fin.castSucc_lt_succ,
      ite_eq_right (lt_irrefl _)]
  · rw [Function.update_of_ne h,same_other U h]; rfl

omit [∀ i, DecidableEq (n i)] in
theorem tail_pairing (hb : ∀ t, (B t)ᴴ * B t = T t)
    (X Y : ∀ i, Mat (n i)) (j : Fin L) :
    ⟪tail j.castSucc (output B X),tail j.castSucc (output B Y)⟫_ℂ =
      reach T (fun i => dyad (X i) (Y i)) j := by
  simp only [tail_inner,reach,Fin.castSucc_le_castSucc_iff,output_inner hb]

omit [∀ i, DecidableEq (n i)] in
theorem tail_mass (hb : ∀ t, (B t)ᴴ * B t = T t) (X : ∀ i, Mat (n i)) (j : Fin L) :
    (↑(‖tail j.castSucc (output B X)‖^2) : ℂ) = reach T (fun i => choiOp (X i)) j := by
  rw [← self]
  exact tail_pairing hb X X j

theorem Test.same_mass (h : Test allowed T) (hb : ∀ t, (B t)ᴴ * B t = T t)
    (U : ∀ i, Gate (n i)) (j : Fin L) :
    ‖tail j.castSucc (output B (mode U j.succ))‖^2 =
    ‖tail j.castSucc (output B (mode U j.castSucc))‖^2 := by
  apply Complex.ofReal_injective
  rw [tail_mass hb,tail_mass hb,next_choi]
  exact h.reach_update (mode_channel U _) (unitary_channel _ (U j).right)

variable [∀ i, Nonempty (n i)]

theorem Test.adjacent (h : Test allowed T) (hb : ∀ t, (B t)ᴴ * B t = T t)
    (U : ∀ i, Gate (n i)) (j : Fin L) :
    ‖tail j.castSucc (output B (mode U j.castSucc))‖^2 * (U j).angle.k ≤
    ‖⟪tail j.castSucc (output B (mode U j.castSucc)),
      tail j.castSucc (output B (mode U j.succ))⟫_ℂ‖ := by
  obtain ⟨F,hF,he⟩ := h.marginal (fun i => (mode_channel U j.castSucc i).1) j
  rw [tail_pairing hb,next_dyad,← he]
  apply (U j).tester_lower (sq_nonneg _) hF
  intro A hA
  rw [he,tail_mass hb]
  exact h.reach_update (mode_channel U _) hA

/-- `angles` is given by `fun i => (U i).angle`. -/
def angles (U : ∀ i, Gate (n i)) := fun i => (U i).angle

/-- The output factor B can be a square root of T or a stack of Kraus
operators. The same plan matches both duration laws and reduces the
absolute overlap separately at every duration. -/
theorem Test.simulated (h : Test allowed T) (hb : ∀ t, (B t)ᴴ * B t = T t)
    (U : ∀ i, Gate (n i)) :
    ∃ p : Plan (angles U) allowed, ∀ j, (p.stop j).Covers
      (Gram.pair (output B (fun i => (U i).minus) j) (output B (fun i => (U i).plus) j)) := by
  let v := fun k => output B (mode U k)
  have hn : ‖tail 0 (v 0)‖^2 = 1 := by
    apply Complex.ofReal_injective
    simp only [v,tail_sq,ite_eq_left (Fin.zero_le _),output_sq hb,Complex.ofReal_one]
    exact h.normalized _ (mode_channel U 0)
  have hz (j) (hj : ¬ allowed j) : v 0 j = 0 ∧ v (Fin.last L) j = 0 := by
    have h0 := Matrix.conjTranspose_mul_self_eq_zero.mp ((hb j).trans (h.forbidden j hj))
    simp [v,output,act,h0]
  obtain ⟨p,_,hp⟩ := (tail_bounds (γ := angles U) v hn (mode_frozen U B)
    (h.same_mass hb U) (h.adjacent hb U) hz).round
  refine ⟨p,?_⟩
  simpa only [v,funext (mode_minus U),funext (mode_plus U)] using hp

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
