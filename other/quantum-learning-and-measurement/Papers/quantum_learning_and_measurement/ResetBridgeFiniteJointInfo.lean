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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteContinuous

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

theorem Joint.fisher (hf : Joint p F) {S : Mat (B × P) → Sq p ℂ} (g : Packing n S)
    (hs : ∀ X, Block.Last.Device X → Physical p (S X))
    (aa : Admissible H) (q : Coordinates (Half B × P) κ) :
    (∑ y, ∑ a,
      (deriv (fun z => productLaw F (S (line H (q.H a) z)) y) 0)^2 /
      productLaw F (S ((split P (halves B)).base H)) y) ≤
      2 * Fintype.card (Half B × P) * n := by
  let w := Registers.wires (Fin n) (B × P)
  let r := measurePacked g hf.1
  have he (y : Ω) (a : κ) :
      (fun z => productLaw F (S (line H (q.H a) z)) y) =
        r.law (family H aa) w y (q.H a) := by
    funext z
    rw [joint_line,Wires.power,show r = _ from rfl,show w = _ from rfl,measurePacked_eq]
    rfl
  have hp (y : Ω) : productLaw F (S ((split P (halves B)).base H)) y =
      r.p (family H aa) w y := by
    rw [Tester.p,Wires.power,show r = _ from rfl,show w = _ from rfl,measurePacked_eq,
      family,Split.model_X]
    rfl
  simp_rw [he,hp]
  simpa only [Tester.fisher, Fintype.card_fin,r,w] using (hf.independent g hs).fisher aa q

lemma full_bound (P : Type) [Fintype P] (B : Type) [Fintype B] (n : ℕ) :
    (2:ℝ) * Fintype.card (Half B × P) * n ≤ 4 * n * Fintype.card (B × P) := by
  simp only [Fintype.card_prod,Half,Fintype.card_fin,Nat.cast_mul]
  have h : ((Fintype.card B / 2 : ℕ) : ℝ) * 2 ≤ Fintype.card B := by
    exact_mod_cast Nat.div_mul_le_self (Fintype.card B) 2
  have hn := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (Nat.cast_nonneg (α := ℝ) (Fintype.card P))) (Nat.cast_nonneg (α := ℝ) n)
  linarith only [hn,show 0 ≤ (n:ℝ) * Fintype.card B * Fintype.card P by positivity]

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
