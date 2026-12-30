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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockPairings
public import Papers.quantum_learning_and_measurement.LearnBridgeDysonWick

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Vacuum moments equal the contour Wick sum for the given spectrum
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Series (bound)
variable {a b c t r : ℝ}
open QuantumLearning.Control.Setting
open QuantumLearning.Control.Readout (sendL send_le atom_eq)
open Wick
variable {ι : Type} [Fintype ι] {M G : ℝ}
    (P : Spectrum ι M) (R : Receiver ι H G)

/-- `sample` is given by `match s.label with | none => 0 | some a => P.field a.2 s.date`. -/
def sample (s : Stamp ι) : P.Space :=
  match s.label with
  | none => 0
  | some a => P.field a.2 s.date

theorem sample_link (a b : Slot ι) (t s : ℝ) :
    link (sample P) (atTime a t) (atTime b s) = bond P a b (t,s) := by
  simp only [link,bond]
  change (if atTime a t ≤ atTime b s then inner ℂ (P.field a.2 t) (P.field b.2 s)
    else inner ℂ (P.field b.2 s) (P.field a.2 t)) = _
  rw [P.field_pair,P.field_pair]

theorem sample_chain (u : Labels ι n) (t : Row ℝ (2 * n)) :
    chain (sample P) n (fun i => atTime (u i) (t i)) = bonds P n u t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain,bonds,sample_link]
    exact congrArg (_ * ·) (ih _ _)

theorem vacuum_wick (u : Labels ι n) (t : Row ℝ (2 * n)) (hk : 2 * n ≤ k) :
    moment (sample P) k (stamps u t) = wick P u t := by
  rw [stamps,wick_moment (sample P) _ hk,wick]
  refine congrArg (_ * ·) (sum_congr rfl fun σ _ => ?_)
  exact sample_chain P (u ∘ σ) (t ∘ σ)

theorem vacuum_odd (u : Row (Slot ι) (2 * n + 1)) (t : Row ℝ (2 * n + 1)) (hk : 2 * n + 1 ≤ k) :
    moment (sample P) k (stamps u t) = 0 :=
  odd_moment (n := n) _ (by simp [stamps]) (by simpa [stamps] using hk)


end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
