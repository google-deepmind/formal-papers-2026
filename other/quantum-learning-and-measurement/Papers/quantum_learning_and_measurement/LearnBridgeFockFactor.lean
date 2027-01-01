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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockMarked

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Factoring the system and bath matrix elements at the same ordered stamps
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
open Wick.Receiver (stock)

theorem enlarged_product (k : ℕ) (l : List (Stamp ι)) :
    (enlarged P R k).product l (seed P R) =
      (scale M k : ℂ)⁻¹ ^ (marked l).length •
        atom (wordKet (sample P) k (marked l)) (R.product l R.input) := by
  induction l with
  | nil =>
    rw [show (marked ([] : List (Stamp ι))).length = 0 from rfl,pow_zero,one_smul]
    rfl
  | cons x l ih =>
    rw [Receiver.product_cons,Receiver.product_cons]
    change (enlarged P R k).factor x.label x.date ((enlarged P R k).product l (seed P R)) = _
    rw [ih,map_smul]
    rcases x with ⟨_|a,t⟩
    · rw [show (enlarged P R k).factor none t = send (E := Space P.Space) R.observe from rfl,
        send_atom]
      rfl
    change _ • ((enlarged P R k).factor (some a) t _) = _
    rw [enlarged_factor,smul_smul,show marked (⟨some a,t⟩::l) =
      (⟨some a,t⟩ : Stamp ι)::marked l from rfl,List.length_cons,pow_succ]
    rfl

theorem enlarged_word (k : ℕ) (u : Row (Slot ι) n) (t : Row ℝ n) :
    (enlarged P R k).word (stamps u t) =
      (scale M k : ℂ)⁻¹ ^ n *
        (moment (sample P) k (stamps u t) * R.word (stamps u t)) := by
  change inner ℂ (seed P R) ((enlarged P R k).product (stock (stamps u t)) (seed P R)) = _
  rw [enlarged_product,marked_length,marked_sorted,inner_smul_right,seed,atom_inner]
  rfl


end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
