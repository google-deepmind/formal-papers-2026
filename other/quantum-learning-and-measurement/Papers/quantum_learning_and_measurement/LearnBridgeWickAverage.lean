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

public import Papers.quantum_learning_and_measurement.LearnBridgeWickBonds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The time integral for a single labelled matching
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
open QuantumLearning.Stationary.Dual

variable {G B C d : ℝ} {p : ℕ} {P Q : Spectrum ι M}
  {f g : List (Stamp ι) → ℂ} {l r : List (Stamp ι)}
variable {k N : ℕ}


/-- `average` is given by `∫ t, bonds P k u t * f (stamps u t ++ l) ∂cube (2*k)`. -/
def average (P : Spectrum ι M) (f : List (Stamp ι) → ℂ) (l : List (Stamp ι))
    (u : Labels ι k) :=
  ∫ t, bonds P k u t * f (stamps u t ++ l) ∂cube (2*k)

theorem average_zero (P : Spectrum ι M) (f : List (Stamp ι) → ℂ) (l : List (Stamp ι))
    (u : Labels ι 0) : average P f l u = f l := by
  simp [average,bonds,stamps]

theorem average_step (P : Spectrum ι M) (h : Tested f B) (a : Slot ι × Slot ι)
    (u : Labels ι k) (l : List (Stamp ι)) :
    average (k := k+1) P f l (prepend a u) =
      average P (insertPair P a.1 a.2 f) l u + average P (insertPair P a.2 a.1 f) l u := by
  unfold average
  have hi := h.bonds_integrable P (k := k+1) (prepend a u) l
  refine (cube_integral (k := 2*k) hi).trans ?_
  rw [← integral_add ((h.insert P a.1 a.2).bonds_integrable P u l)
      ((h.insert P a.2 a.1).bonds_integrable P u l)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← mul_add,← h.square_split,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [bonds_prepend,stamps_prepend,squareTerm]
  ring

namespace Receiver
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R : Receiver ι H G)

theorem average_advance (P : Spectrum ι M) (h : Tested f B) (l : List (Stamp ι))
    (u : Labels ι k) :
    average P (R.advance P f) l u =
      ∑ v, (R.charge v:ℂ) * average P (insertPair P v.1 v.2 f) l u := by
  unfold average
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun v _ => ((h.insert P v.1 v.2).bonds_integrable P u l).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only [advance]
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem average_full (P : Spectrum ι M) (h : Tested f B) (l : List (Stamp ι))
    (u : Labels ι k) :
    (∑ a : Index ι, (R.charge a:ℂ) * average (k := k+1) P f l (prepend a u)) =
      2 * average P (R.advance P f) l u := by
  simp_rw [average_step P h,mul_add]
  rw [sum_add_distrib,two_mul,R.average_advance P h]
  refine congrArg₂ (· + ·) rfl ?_
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun v =>
    congrArg (fun c : ℝ => (c:ℂ) * average P (insertPair P v.2 v.1 f) l u)
      (mul_comm _ _)


end Receiver
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
