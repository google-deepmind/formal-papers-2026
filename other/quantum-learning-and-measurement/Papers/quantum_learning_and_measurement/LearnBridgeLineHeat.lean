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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineGaussianShift

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Pair recursion as half the sum of the two directional squares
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
variable {p j n m : ℕ}

theorem moment_linear (i : ι) (hc : Envelope c a) (hd : Envelope d b)
    (hf : Tested f B) (hg : Tested g C) (k p j : ℕ) (l : List (Stamp ι)) (x y : ℂ) :
    moment i c d (fun l => x*f l + y*g l) k p j l =
      x * moment i c d f k p j l + y * moment i c d g k p j l := by
  simp only [moment]
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((monomial_int i hc hd hf k p j l).const_mul _)
      ((monomial_int i hc hd hg k p j l).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [monomial,layer_add i (mixed hc hd u) hf hg one_in]
  ring

/-- `heat` is given by `(1/2:ℂ) * push i c 1 (push i c 1 f) l + (1/2:ℂ) * push i d 1 (push i d 1
f) l`. -/
def heat (i : ι) (c d : ℝ → ℝ) (f : List (Stamp ι) → ℂ) (l : List (Stamp ι)) :=
  (1/2:ℂ) * push i c 1 (push i c 1 f) l + (1/2:ℂ) * push i d 1 (push i d 1 f) l

theorem moment_pair (i : ι) (hc : Envelope c a) (hd : Envelope d b) (h : Tested f B)
    (k : ℕ) (l : List (Stamp ι)) :
    moment i c d f (k+2) 0 0 l = 2 * (k+1:ℂ) * moment i c d (heat i c d f) k 0 0 l := by
  have h₁ := push_test i hc h one_in
  have h₂ := push_test i hd h one_in
  rw [moment_next i hc hd h,gaussian_shift i hc hd h₁ (k+1) 0 0,
    moment_flip i c d (push i d 1 f),gaussian_shift i hd hc h₂ (k+1) 0 0]
  simp only [Nat.cast_zero,zero_mul,zero_add,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  unfold heat
  rw [moment_flip i d c,moment_linear i hc hd (push_test i hc h₁ one_in)
    (push_test i hd h₂ one_in)]
  ring

theorem moment_one (i : ι) (hc : Envelope c a) (hd : Envelope d b)
    (h : Tested f B) (l : List (Stamp ι)) : moment i c d f 1 0 0 l = 0 := by
  rw [moment_next i hc hd h 0,moment_zero,moment_zero]
  simp [normal]

/-- `mean` is given by `moment i c d f k 0 0 l / (k.factorial:ℂ)`. -/
def mean (i : ι) (c d : ℝ → ℝ) (f : List (Stamp ι) → ℂ)
    (k : ℕ) (l : List (Stamp ι)) := moment i c d f k 0 0 l / (k.factorial:ℂ)

theorem mean_zero (i : ι) (c d : ℝ → ℝ) (f : List (Stamp ι) → ℂ)
    (l : List (Stamp ι)) : mean i c d f 0 l = f l := by
  simp [mean,moment_zero]

theorem mean_pair (i : ι) (hc : Envelope c a) (hd : Envelope d b)
    (h : Tested f B) (k : ℕ) (l : List (Stamp ι)) :
    mean i c d f (k+2) l = 2 * mean i c d (heat i c d f) k l / (k+2:ℂ) := by
  rw [mean,mean,moment_pair i hc hd h,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  have h₁ : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have h₂ : (k:ℂ)+2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k+1)
  rw [add_assoc (k:ℂ),one_add_one_eq_two]
  field_simp


end Expansion
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
