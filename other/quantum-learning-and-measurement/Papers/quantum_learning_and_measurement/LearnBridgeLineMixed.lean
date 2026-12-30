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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineFace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Polynomial contour coefficients driven by two independent normal coordinates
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

theorem one_in : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩

/-- `mix` is given by `x.1*c t + x.2*d t`. -/
def mix (c d : ℝ → ℝ) (x : Seed) (t : ℝ) := x.1*c t + x.2*d t

theorem mixed (hc : Envelope c a) (hd : Envelope d b) (x : Seed) :
    Envelope (mix c d x) (|x.1| * a + |x.2| * b) := by
  refine ⟨(hc.strong.const_mul _).add (hd.strong.const_mul _),fun t => ?_⟩
  unfold mix
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hc.bound _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hd.bound _) (abs_nonneg _))

/-- `monomial` is given by `(cross p j x : ℂ) * layer i (mix c d x) 1 f k l`. -/
def monomial (i : ι) (c d : ℝ → ℝ) (f : List (Stamp ι) → ℂ)
    (k p j : ℕ) (l : List (Stamp ι)) (x : Seed) :=
  (cross p j x : ℂ) * layer i (mix c d x) 1 f k l

/-- `moment` is given by `∫ x, monomial i c d f k p j l x ∂seeds`. -/
def moment (i : ι) (c d : ℝ → ℝ) (f : List (Stamp ι) → ℂ)
    (k p j : ℕ) (l : List (Stamp ι)) :=
  ∫ x, monomial i c d f k p j l x ∂seeds

theorem monomial_next (i : ι) (hc : Envelope c a) (hd : Envelope d b) (h : Tested f B)
    (k p j : ℕ) (l : List (Stamp ι)) (x : Seed) :
    monomial i c d f (k+1) p j l x =
      monomial i c d (push i c 1 f) k (p+1) j l x +
      monomial i c d (push i d 1 f) k p (j+1) l x := by
  have he := layer_linear i hc hd h x.1 x.2 (mixed hc hd x) one_in k
  change layer i (mix c d x) 1 f (k+1) = fun l =>
    (x.1:ℂ) * layer i (mix c d x) 1 (push i c 1 f) k l +
    (x.2:ℂ) * layer i (mix c d x) 1 (push i d 1 f) k l at he
  simp only [monomial,he,cross,pow_succ,Complex.ofReal_mul]
  ring

theorem monomial_int (i : ι) (hc : Envelope c a) (hd : Envelope d b) (h : Tested f B)
    (k p j : ℕ) (l : List (Stamp ι)) :
    Integrable (monomial i c d f k p j l) seeds := by
  induction k generalizing B f p j with
  | zero =>
    exact ((cross_int p j).ofReal (𝕜 := ℂ)).mul_const (f l)
  | succ k ih =>
    rw [show monomial i c d f (k+1) p j l = _ from funext (monomial_next i hc hd h k p j l)]
    exact (ih (push_test i hc h one_in) _ _).add (ih (push_test i hd h one_in) _ _)

theorem moment_next (i : ι) (hc : Envelope c a) (hd : Envelope d b) (h : Tested f B)
    (k p j : ℕ) (l : List (Stamp ι)) :
    moment i c d f (k+1) p j l =
      moment i c d (push i c 1 f) k (p+1) j l +
      moment i c d (push i d 1 f) k p (j+1) l := by
  rw [moment,show monomial i c d f (k+1) p j l = _ from funext (monomial_next i hc hd h k p j l)]
  exact integral_add (monomial_int i hc hd (push_test i hc h one_in) _ _ _ _)
    (monomial_int i hc hd (push_test i hd h one_in) _ _ _ _)

theorem moment_zero (i : ι) (c d : ℝ → ℝ) (f : List (Stamp ι) → ℂ)
    (p j : ℕ) (l : List (Stamp ι)) :
    moment i c d f 0 p j l = ((∫ t, t^p ∂normal : ℝ) : ℂ) *
      ((∫ t, t^j ∂normal : ℝ) : ℂ) * f l := by
  simp only [moment,monomial,layer,integral_mul_const,integral_complex_ofReal,
    cross_mean,Complex.ofReal_mul]


end Expansion
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
