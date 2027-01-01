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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewExtractor

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Reuse Reuse.Compete
open QuantumLearning.GatePair QuantumLearning.CombFactor Phase.UnitaryMemory

variable {A B D J : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype D] [Fintype J]
  {V : Submodule ℝ (Mat A)} {M : ℝ → Mat A} {X Y Z : Mat A}
  {m n k : ℕ} {L : Set (List ℕ)} {γ : GatePair.Angle}

/-- Fields of `Installs` for the companion construction: `normalized`, `phase`. -/
structure Installs (V : Submodule ℝ (Mat A)) (M : ℝ → Mat A) (C : Operation A Bit) : Prop where
  /-- `Installs.normalized` has type `∀ X, proc V X → Channel (C.push X)`. -/
  normalized : ∀ X, proc V X → Channel (C.push X)
  /-- `Installs.phase` has type `∀ t, C.push (M t) = choiOp (twist t)`. -/
  phase : ∀ t, C.push (M t) = choiOp (twist t)

theorem install (h : Rotor V M) : ∃ C : Operation A Bit, Installs V M C := by
  obtain ⟨Z,⟨F,G,hf,hg,hz⟩,he⟩ := h.witness
  obtain ⟨U,W,hu,hw,huv⟩ := twinGram hz 1
  simp only [Nat.cast_one,one_smul] at hu hw huv
  let S := fun i : Bool => if i then W else U
  have hh (i : Bool) : tester V ((S i)ᴴ * S i) := by
    cases i
    · change tester V (Uᴴ * U)
      rwa [hu]
    · change tester V (Wᴴ * W)
      rwa [hw]
  refine ⟨extract S,fun X hx => extract_channel S hh hx,fun t => ?_⟩
  exact extract_phase S (h.physical t).1 (fun i => (hh _).2 _ (h.physical _)) t
    (by change (M t * (Uᴴ * W)).trace = _; rw [huv,he])

/-- `bearing` is given by `if s then γ.θ else -γ.θ`. -/
def bearing (γ : GatePair.Angle) (s : Bool) := if s then γ.θ else -γ.θ

lemma selected_gate (γ : GatePair.Angle) (s : Bool) :
    (Gate.signed γ).select s = twist (bearing γ s) := by
  cases s
  · change (Gate.signed γ).minus = _
    simp only [Gate.signed_minus,twist,bearing,Complex.ofReal_neg,Bool.false_eq_true,ite_false]
  · exact Gate.signed_plus γ

theorem Installs.selected {C : Operation A Bit} (h : Installs V M C)
    (γ : GatePair.Angle) (s : Bool) :
    C.push (M (bearing γ s)) = choiOp ((Gate.signed γ).select s) := by
  rw [h.phase,selected_gate]

/-- `compose` in the companion construction. -/
def compose (T : Operation A B) (U : Operation B D) : Operation A D where
  aux := U.aux × T.aux
  finite := inferInstance
  op p := U.op p.1 * T.op p.2

omit [DecidableEq A] [Fintype D] in
theorem compose_push (T : Operation A B) (U : Operation B D) (X : Mat A) :
    (compose T U).push X = U.push (T.push X) := by
  simp only [compose,Operation.push,Matrix.mul_sum,Matrix.sum_mul,
    conjTranspose_mul,Matrix.mul_assoc]
  exact Fintype.sum_prod_type (fun p : U.aux × T.aux =>
    U.op p.1 * (T.op p.2 * (X * ((T.op p.2)ᴴ * (U.op p.1)ᴴ))))

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
