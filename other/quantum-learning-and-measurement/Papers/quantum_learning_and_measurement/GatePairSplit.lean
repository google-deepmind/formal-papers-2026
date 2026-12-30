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

public import Papers.quantum_learning_and_measurement.GatePairProducts
public import Papers.quantum_learning_and_measurement.GatePairTrace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Duration readouts that enforce the constraints for all inputs

The qubit is routed entirely into the continuing branch at a forbidden
duration. At the last allowed ending it is routed entirely into the
stopping branch. This also specifies the behavior outside the span of
the two designed states.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

/-- Abbreviation for `Matrix (Bool ⊕ Bool) Bool ℂ`. -/
abbrev Read := Matrix (Bool ⊕ Bool) Bool ℂ

/-- `endNow` is given by `fromRows 1 0`. -/
def endNow : Read := fromRows 1 0
/-- `goOn` is given by `fromRows 0 1`. -/
def goOn : Read := fromRows 0 1

theorem end_iso : endNowᴴ * endNow = 1 := by
  simp [endNow,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows]

theorem go_iso : goOnᴴ * goOn = 1 := by
  simp [goOn,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows]

theorem act_end (x : Ket Bool) : act endNow x = join x 0 := by
  rw [act,endNow,fromRows_mulVec,one_mulVec,zero_mulVec]; rfl

theorem act_go (x : Ket Bool) : act goOn x = join 0 x := by
  rw [act,goOn,fromRows_mulVec,one_mulVec,zero_mulVec]; rfl

theorem Gram.state_zero (s : Bool) : (0 : Gram).state s = 0 := by
  have h : ⟪(0 : Gram).state s,(0 : Gram).state s⟫_ℂ = 0 := by
    rw [Gram.code 0 s s]
    cases s <;> exact Complex.ofReal_zero
  exact inner_self_eq_zero.mp h

theorem Gram.Split.no_left {G P Q : Gram} (h : G.Split P Q) (hp : P = 0) : G = Q := by
  subst P
  exact Gram.ext (h.left.trans (zero_add _)) (h.right.trans (zero_add _))
    (h.cross.trans (zero_add _))

theorem Gram.Split.no_right {G P Q : Gram} (h : G.Split P Q) (hq : Q = 0) : G = P := by
  subst Q
  exact Gram.ext (h.left.trans (add_zero _)) (h.right.trans (add_zero _))
    (h.cross.trans (add_zero _))

variable {L : ℕ} {γ : Fin L → Angle} {allowed : Fin L → Prop}

/-- `Final` is given by `allowed j ∧ ∀ i, j < i → ¬ allowed i`. -/
def Final (allowed : Fin L → Prop) (j : Fin L) :=
  allowed j ∧ ∀ i, j < i → ¬ allowed i

theorem Plan.exhausted (p : Plan γ allowed) (k : Fin (L + 1))
    (h : ∀ i : Fin L, k ≤ i.castSucc → ¬ allowed i) : p.live k = 0 := by
  induction k using Fin.reverseInduction with
  | last => exact p.last
  | cast j ih =>
    have he := (p.split j).no_left (p.forbidden j (h j le_rfl))
    have he' := he.trans (ih fun i hi => h i (Fin.castSucc_lt_succ.le.trans hi))
    exact Gram.zero_of_diag (congrArg Gram.a he') (congrArg Gram.b he')

theorem Plan.total (p : Plan γ allowed) (f : Gram → ℝ)
    (hf : ∀ j, f (p.live j.castSucc) = f (p.stop j) + f (p.live j.succ))
    (hz : f 0 = 0) : ∑ j, f (p.stop j) = f Gram.fresh := by
  have h := (Fin.sum_univ_castSucc (fun i => f (p.live i))).symm.trans
    (Fin.sum_univ_succ (fun i => f (p.live i)))
  simpa only [p.last,p.first,hf,hz,add_zero,Finset.sum_add_distrib,add_left_inj] using h

theorem Plan.probabilities (p : Plan γ allowed) :
    (∑ j, (p.stop j).a) = 1 ∧ (∑ j, (p.stop j).b) = 1 :=
  ⟨p.total Gram.a (fun j => (p.split j).left) rfl,
    p.total Gram.b (fun j => (p.split j).right) rfl⟩

theorem Plan.splitter (p : Plan γ allowed) (j : Fin L) :
    ∃ R : Read, Rᴴ * R = 1 ∧
      (∀ i, act R (((p.live j.castSucc).step (γ j)).state i) =
        join ((p.stop j).state i) ((p.live j.succ).state i)) ∧
      (¬ allowed j → R = goOn) ∧ (Final allowed j → R = endNow) := by
  by_cases ha : allowed j
  · by_cases hf : Final allowed j
    · have hz := p.exhausted j.succ (fun i hi => hf.2 i (Fin.succ_le_castSucc_iff.mp hi))
      refine ⟨endNow,end_iso,fun i => ?_,fun h => False.elim (h ha),fun _ => rfl⟩
      rw [act_end,(p.split j).no_right hz,hz,Gram.state_zero]
    · obtain ⟨R,hR,he⟩ := (p.split j).instrument
      exact ⟨R,hR,he,fun h => False.elim (h ha),fun h => False.elim (hf h)⟩
  · have hz := p.forbidden j ha
    refine ⟨goOn,go_iso,fun i => ?_,fun _ => rfl,fun h => False.elim (ha h.1)⟩
    rw [act_go,(p.split j).no_left hz,hz,Gram.state_zero]

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
