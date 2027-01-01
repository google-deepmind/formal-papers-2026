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

public import Papers.quantum_learning_and_measurement.LearnBridgeContourSides

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Real modulation paths for a simultaneous eigenbasis of all system factors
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

/-- Fields of `Path` for real modulation paths for a simultaneous eigenbasis of all system
factors: `atLabel`, `strong`, `small`. -/
structure Path (ι : Type) where
  /-- `Path.atLabel` has type `ι → ℝ → ℝ`. -/
  atLabel : ι → ℝ → ℝ
  /-- `Path.strong` has type `∀ i, StronglyMeasurable (atLabel i)`. -/
  strong : ∀ i, StronglyMeasurable (atLabel i)
  /-- `Path.small` has type `∀ i t, |atLabel i t| ≤ 1`. -/
  small : ∀ i t, |atLabel i t| ≤ 1

namespace Path

variable (u v : Path ι)

/-- `sign` is given by `match a with | none => 1 | some (false,i) => Complex.I * u.atLabel i t |
some (true,i) => -Complex.I * v.atLabel i t`. -/
def sign (a : Tag ι) (t : ℝ) : ℂ :=
  match a with
  | none => 1
  | some (false,i) => Complex.I * u.atLabel i t
  | some (true,i) => -Complex.I * v.atLabel i t

omit [Fintype ι] in
theorem sign_bound (a : Tag ι) (t : ℝ) : ‖u.sign v a t‖ ≤ 1 := by
  rcases a with _ | ⟨_|_,i⟩
  · exact norm_one.le
  · simpa [sign,Real.norm_eq_abs] using u.small i t
  simpa [sign,Real.norm_eq_abs] using v.small i t

omit [Fintype ι] in
theorem sign_strong (a : Tag ι) : StronglyMeasurable (u.sign v a) := by
  rcases a with _ | ⟨_|_,i⟩
  · exact stronglyMeasurable_const
  · exact (show Continuous (fun t : ℝ => Complex.I * t) by fun_prop).comp_stronglyMeasurable
      (u.strong i)
  exact (show Continuous (fun t : ℝ => -Complex.I * t) by fun_prop).comp_stronglyMeasurable
    (v.strong i)

/-- `monomial` is given by `(l.map (fun e => u.sign v e.label e.date)).prod`. -/
def monomial (l : List (Stamp ι)) := (l.map (fun e => u.sign v e.label e.date)).prod

omit [Fintype ι] in
theorem monomial_cons (e : Stamp ι) (l : List (Stamp ι)) :
    u.monomial v (e :: l) = u.sign v e.label e.date * u.monomial v l := by
  simp [monomial]

omit [Fintype ι] in
theorem monomial_append (l r : List (Stamp ι)) :
    u.monomial v (l ++ r) = u.monomial v l * u.monomial v r := by
  simp [monomial]

omit [Fintype ι] in
theorem monomial_bound (l : List (Stamp ι)) : ‖u.monomial v l‖ ≤ 1 := by
  induction l with
  | nil => exact norm_one.le
  | cons e l ih =>
    rw [monomial_cons,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (u.sign_bound v _ _)).trans ih

omit [Fintype ι] in
theorem monomial_symm : Symmetric (u.monomial v) :=
  fun h => (h.map _).prod_eq

omit [Fintype ι] in
theorem monomial_test : Tested (u.monomial v) 1 := by
  refine ⟨?_,u.monomial_symm v,u.monomial_bound v⟩
  intro Y m l
  induction l with
  | nil => exact stronglyMeasurable_const
  | cons a l ih =>
    simp only [read,List.map_cons,Timer.read,monomial_cons]
    exact ((u.sign_strong v a.label).comp_measurable a.measurable).mul ih


end Path
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
