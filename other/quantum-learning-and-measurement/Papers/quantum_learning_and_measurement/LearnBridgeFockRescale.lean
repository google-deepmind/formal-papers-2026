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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockNormalized

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Cancellation of the cutoff scale on the deterministic generator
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

theorem directed_enlarged (k : ℕ) : Dyson.directed (enlarged P R k) = motion P R k := by
  funext t
  rw [motion,coupling,Finset.smul_sum,Dyson.directed]
  refine sum_congr rfl fun i _ => ?_
  change ((scale M k * R.strength i : ℝ) : ℂ) •
    (-Complex.I • normalized P R k i t) = _
  rw [normalized,Complex.ofReal_mul,smul_smul,smul_smul,smul_smul]
  refine congrArg (· • _) ?_
  have hs := scale_ne M k
  field_simp

theorem enlarged_sizes (k : ℕ) (u : Row (Slot ι) n) :
    (enlarged P R k).sizes u = (scale M k : ℂ)^n * R.sizes u := by
  change (∏ i, ((scale M k * R.strength (u i).2 : ℝ) : ℂ)) = _
  simp only [Complex.ofReal_mul,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    Receiver.sizes]

theorem enlarged_factor (k : ℕ) (a : Slot ι) (t : ℝ) (v : Space P.Space) (w : H) :
    (enlarged P R k).factor (some a) t (atom v w) =
      (scale M k : ℂ)⁻¹ • atom (field k (P.field a.2 t) v) (R.factor (some a) t w) := by
  rcases a with ⟨_|_,i⟩
  all_goals
    simp only [Receiver.factor,show (enlarged P R k).field = normalized P R k from rfl,
      normalized,smul_apply,action_atom,atom_smul]
    rw [smul_comm]


end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
