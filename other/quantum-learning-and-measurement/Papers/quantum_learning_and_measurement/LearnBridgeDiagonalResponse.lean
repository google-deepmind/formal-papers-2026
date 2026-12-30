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

public import Papers.quantum_learning_and_measurement.LearnBridgeDiagonalAction

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Gaussian expectation for a common eigenbasis with arbitrary real profiles
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

variable {G B C : ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Receiver

variable (R : Receiver ι H G)
variable {P Q : Spectrum ι M} {p : ℕ} {d : ℝ}
  {f g : List (Stamp ι) → ℂ} {l r : List (Stamp ι)}

open QuantumLearning.Stationary.Dual
variable {x y : H} {u v : Path ι} {α : Type} [Fintype α]

variable {R}

theorem Paths.series (D : R.Paths α) (P : Spectrum ι M) :
    HasSum (R.term P) (∑ i : α × α, D.gram i.1 i.2 *
      Complex.exp (R.exponent P (D.path i.1) (D.path i.2))) := by
  rw [Complex.exp_eq_exp_ℂ]
  refine (hasSum_sum (s := univ)
    (f := fun (i : α × α) (n : ℕ) => D.gram i.1 i.2 *
      (R.exponent P (D.path i.1) (D.path i.2) ^ n / n.factorial))
    (a := fun i : α × α => D.gram i.1 i.2 *
      NormedSpace.exp (R.exponent P (D.path i.1) (D.path i.2)))
    (fun i _ => (NormedSpace.expSeries_div_hasSum_exp
      (R.exponent P (D.path i.1) (D.path i.2))).mul_left (D.gram i.1 i.2))).congr_fun (fun n => ?_)
  simp only [term,D.raw _ _ valid_nil,Path.monomial,List.map_nil,List.prod_nil,mul_one,
    Finset.sum_div,mul_div_assoc]

theorem Paths.response (D : R.Paths α) (P : Spectrum ι M) :
    R.response P = ∑ a, ∑ b, D.gram a b *
      Complex.exp (R.exponent P (D.path a) (D.path b)) := by
  rw [Receiver.response,(D.series P).tsum_eq,Fintype.sum_prod_type]


end Receiver
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
