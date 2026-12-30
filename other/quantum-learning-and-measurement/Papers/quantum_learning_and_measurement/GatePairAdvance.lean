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

public import Papers.quantum_learning_and_measurement.GatePairIndex
public import Papers.quantum_learning_and_measurement.GatePairOperators

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Extending the live operator on a prefix

The two new effects satisfy the mass identity on every independent
channel assignment. Their Kraus representations prepare the two
prescribed pairs on the hypotheses of interest.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

variable {L : ℕ} {n : Fin L → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {U : ∀ i, Gate (n i)} {I : Finset (Fin L)} {j : Fin L} {allowed : Fin L → Prop}

/-- `signal` is given by `vector (fun i => (U i).select s) I`. -/
def signal (U : ∀ i, Gate (n i)) (I : Finset (Fin L)) (s : Bool) :=
  vector (fun i => (U i).select s) I

theorem Gram.fresh_state (s : Bool) : Gram.fresh.state s = qubit 1 0 := by
  cases s <;> simp [Gram.state,Gram.t,Gram.u,Gram.fresh]

theorem start (U : ∀ i, Gate (n i)) :
    ∃ R : Mat (Basis n ∅), Implements (signal U ∅) Gram.fresh R ∧
      ∀ X : ∀ i, Mat (Site n i), (R * data X ∅).trace = 1 := by
  let W : Matrix Bool (Basis n ∅) ℂ := Matrix.of fun i _ => qubit 1 0 i
  refine ⟨Wᴴ * W,⟨Unit,inferInstance,fun _ => W,by simp,fun s => ?_⟩,?_⟩
  · refine ⟨fun _ => 1,by simp,fun _ => ?_⟩
    rw [one_smul,Gram.fresh_state]
    ext i
    simp [act,W,signal,vector,Matrix.mulVec,dotProduct]
  · intro X
    simp [Matrix.trace,Matrix.mul_apply,W,qubit,conjTranspose_apply,data,Stream.tensor_apply]

theorem Implements.advance {G P Q : Gram} {R : Mat (Basis n I)} {M : Stage (n j)}
    (hR : Implements (signal U I) G R) (hM : M.Realizes (U j) G P Q)
    {J : Finset (Fin L)} (hj : j ∉ I) (he : insert j I = J) :
    ∃ A B : Mat (Basis n J), Implements (signal U J) P A ∧ Implements (signal U J) Q B ∧
      (M.split = goOn → A = 0) ∧ (M.split = endNow → B = 0) ∧
      ∀ X : ∀ i, Mat (Site n i), (∀ i, Channel (X i)) →
        (A * data X J).trace + (B * data X J).trace = (R * data X I).trace := by
  subst J
  obtain ⟨k,f,W,rfl,hw⟩ := hR
  let e := unpack n hj
  have ha := Stage.effect_implements hM (e := e) (y := signal U (insert j I))
    (fun s => unpack_vector hj (fun i => (U i).select s)) hw
  exact ⟨_,_,ha false,ha true,M.effect_zero e W false,M.effect_zero e W true,
    fun X hx => M.effect_mass W (unpack_data hj X) (hx j)⟩

/-- `past` is given by `Finset.univ.filter (fun i : Fin L => i.castSucc < k)`. -/
def past (k : Fin (L + 1)) := Finset.univ.filter (fun i : Fin L => i.castSucc < k)

theorem mem_past {k : Fin (L + 1)} : j ∈ past k ↔ j.castSucc < k := by simp [past]

theorem past_zero : past (0 : Fin (L+1)) = ∅ := by ext; simp [mem_past]

theorem past_last : past (Fin.last L) = Finset.univ := by ext; simp [mem_past]

theorem past_succ (j : Fin L) : past j.succ = Finset.Iic j := by
  ext
  simp [mem_past, Fin.castSucc_lt_succ_iff]

theorem not_past (j : Fin L) : j ∉ past j.castSucc := by simp [mem_past]

theorem past_insert (j : Fin L) : insert j (past j.castSucc) = Finset.Iic j := by
  ext i
  simp [mem_past,Fin.castSucc_lt_castSucc_iff,le_iff_eq_or_lt]

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
