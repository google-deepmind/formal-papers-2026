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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteIntegrated

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.FinitePorts
open QuantumLearning.Block QuantumLearning.Block.Last QuantumLearning.Block.Lower
open Finset
variable {B P κ Ω I D T A : Type}
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype κ] [DecidableEq κ] [Fintype Ω] [Fintype I] [DecidableEq I]
  [Fintype T] [DecidableEq T] [Nonempty T] [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype D] [DecidableEq D]
  {n : ℕ} {ε η : ℝ}
  {H : Mat (Half B × P)} {ha : Admissible H}
  {t : Block.Tester Ω I (Mat D)} {w : Wires I (B × P) (Mat D)}
  {q : Coordinates (Half B × P) κ}
open QuantumLearning.CombFactor
variable {p q' : List Port} {pre : Earlier T}
  {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {e : history p ≃ B × T × A}
variable {F : Ω → Mat (Fin n → history p)}
omit [Nonempty B] [Nonempty P]
variable {S : Mat (B × P) → Sq p ℂ} {G : Mat (Half B × P)}

lemma block_path (g : Packing n S) (H G : Mat (Half B × P)) :
    Differentiable ℝ (fun z => _root_.Papers.quantum_learning_and_measurement.Phase.copies n (S
        (line H G z))) := by
  let w := Registers.wires (Fin n) (B × P)
  let L := (g.apply.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have he : (fun z => _root_.Papers.quantum_learning_and_measurement.Phase.copies n (S (line H G
      z))) =
      L ∘ w.power ∘ (line H G) := by
    funext z
    change _ = g.apply (w.power (line H G z))
    rw [Wires.power,show w = _ from rfl,Registers.packed]
    exact (g.tensor (fun _ => line H G z)).symm
  rw [he]
  have hd : Differentiable ℝ (line H G) := by unfold line; fun_prop
  exact L.differentiable.comp ((w.power_smooth.differentiable one_ne_zero).comp hd)

lemma directional (g : Packing n S) (H G : Mat (Half B × P))
    (E : Mat (Fin n → history p)) :
    deriv (fun z => _root_.Papers.quantum_learning_and_measurement.Phase.rp E
        (_root_.Papers.quantum_learning_and_measurement.Phase.copies n (S (line H G z)))) 0 =
      _root_.Papers.quantum_learning_and_measurement.Phase.rp E
        (deriv (fun z => _root_.Papers.quantum_learning_and_measurement.Phase.copies n (S (line H G
            z))) 0) := by
  have ht := (block_path g H G 0).hasDerivAt
  exact ((_root_.Papers.quantum_learning_and_measurement.Phase.pairMap
      E).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 ht).deriv

theorem Joint.directions (hf : Joint p F) (g : Packing n S)
    (hs : ∀ X, Block.Last.Device X → Physical p (S X))
    (aa : Admissible H) (q : Coordinates (Half B × P) κ) :
    ∑ y, scoreTerm (_root_.Papers.quantum_learning_and_measurement.Phase.copies n (S ((split P
        (halves B)).base H)))
      (fun a => deriv (fun z => _root_.Papers.quantum_learning_and_measurement.Phase.copies n (S
          (line H (q.H a) z))) 0)
      (F y) ≤ 2 * Fintype.card (Half B × P) * n := by
  have he := hf.fisher g hs aa q
  simp only [scoreTerm]
  simp only [productLaw,directional g] at he
  exact he

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
