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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineWaveProducts

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Equality of the heat operator and Wick pair insertion on a line spectrum
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

namespace Lines
namespace Expansion

open Wick
variable {ι Y : Type} [MeasurableSpace Y] {i : ι} {q t s a b B C : ℝ}
  {f g : List (Stamp ι) → ℂ} {c d : ℝ → ℝ} {k r : ℕ} {l : List (Stamp ι)}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Series (bound bound_sum)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : ℝ → Op H} {G : ℝ}

open Wick.Receiver (stock)
variable [Fintype ι] (R : Receiver ι H G)
variable {M : ℝ} {z : Line}

/-- `doubleWord` is given by `(R.charge (u,v) : ℂ) * integrand P u v f l p`. -/
def doubleWord (P : Spectrum ι M) (f : List (Stamp ι) → ℂ) (l : List (Stamp ι))
    (p : Domain) (u v : Slot ι) :=
  (R.charge (u,v) : ℂ) * integrand P u v f l p

theorem advance_integral (P : Spectrum ι M) (h : Tested f B) (l : List (Stamp ι)) :
    R.advance P f l = ∫ p, ∑ u : Slot ι, ∑ v : Slot ι, doubleWord R P f l p u v ∂law := by
  rw [Receiver.advance,Fintype.sum_prod_type]
  have hi (u v : Slot ι) : Integrable (fun p => doubleWord R P f l p u v) law :=
    (h.integrable P u v l).const_mul _
  rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ (fun v _ => hi u v))]
  refine sum_congr rfl fun u _ => ?_
  rw [integral_finsetSum _ (fun v _ => hi u v)]
  exact sum_congr rfl fun v _ => (integral_const_mul _ _).symm

theorem one_label (i : ι) (h : admissible M s z) (f : List (Stamp ι) → ℂ)
    (l : List (Stamp ι)) (p : Domain) :
    ∑ u : Slot ι, ∑ v : Slot ι, doubleWord R (spike i h) f l p u v =
    ∑ u : Bool, ∑ v : Bool, doubleWord R (spike i h) f l p (u,i) (v,i) := by
  classical
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_eq_single i]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_eq_single i]
    · intro j _ hj
      simp only [doubleWord,integrand,absent i h i j (Or.inr hj),zero_mul,mul_zero]
    simp
  · intro j _ hj
    exact sum_eq_zero fun v _ => by
      rcases v with ⟨w,k⟩
      simp only [doubleWord,integrand,absent i h j k (Or.inl hj),zero_mul,mul_zero]
  simp

theorem quadrature_sum (i : ι) (h : admissible M s z) (f : List (Stamp ι) → ℂ)
    (l : List (Stamp ι)) (p : Domain) :
    ∑ u : Bool, ∑ v : Bool, doubleWord R (spike i h) f l p (u,i) (v,i) =
      quadratic i (cosine z (R.strength i)) f l p +
        quadratic i (sine z (R.strength i)) f l p := by
  have hw := congrArg Complex.ofReal (wave_product h.1 (R.strength i) p.1 p.2)
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at hw
  simp only [Fintype.sum_bool,doubleWord,Receiver.charge,integrand,active_kernel,
    Complex.ofReal_mul,addPair,quadratic,act]
  linear_combination -(f (atTime (false,i) p.1 :: atTime (false,i) p.2 :: l) +
    f (atTime (false,i) p.1 :: atTime (true,i) p.2 :: l) + f (atTime (true,i) p.1 :: atTime (false,
        i) p.2 :: l) +
    f (atTime (true,i) p.1 :: atTime (true,i) p.2 :: l)) * hw

theorem heat_advance (i : ι) (h : admissible M s z) (hf : Tested f B) :
    R.advance (spike i h) f = heat i (cosine z (R.strength i)) (sine z (R.strength i)) f := by
  funext l
  rw [advance_integral R _ hf,heat_eq i (cosine_bound _ _) (sine_bound _ _) hf]
  exact integral_congr_ae (Eventually.of_forall fun p =>
    (one_label R i h f l p).trans (quadrature_sum R i h f l p))


end Expansion
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
