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

public import Papers.quantum_learning_and_measurement.LearnBridgeBatchedIdentification

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Positive spectral measures realizing each classical line with two equal atoms
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

open Info ProductTest
variable {N k batches : ℕ} {p q δ ε : ℝ} {O : Type}

variable {d : Option BinaryDevice} {B : BinaryDevice}
  {f : I → O → ℝ} {K : Line → I → ℝ}

open Bands Spectrum Wick


open scoped Classical in
/-- `freq` is given by `2*Real.pi*n`. -/
def freq (n : ℤ) := 2*Real.pi*n

open scoped Classical in
/-- `admissible` is given by `0 ≤ z.2 ∧ z.2 * profile s (freq z.1) ≤ M`. -/
def admissible (M s : ℝ) (z : Line) :=
  0 ≤ z.2 ∧ z.2 * profile s (freq z.1) ≤ M

open scoped Classical in
/-- `paired` is given by `atoms (fun i : Fin 2 => if i = 0 then freq n else -freq n) (fun _ =>
a/2)`. -/
def paired (n : ℤ) (a : ℝ) : Measure ℝ :=
  atoms (fun i : Fin 2 => if i = 0 then freq n else -freq n) (fun _ => a/2)

open scoped Classical in
theorem pair_finite (n : ℤ) (a : ℝ) : IsFiniteMeasure (paired n a) :=
  DiscreteLaw.finite _ _

open scoped Classical in
theorem pair_law (n : ℤ) (ha : 0 ≤ a) : DiscreteLaw (paired n a) :=
  ⟨2,_,_,(fun _ => div_nonneg ha zero_le_two),rfl⟩

open scoped Classical in
theorem pair_integral {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (n : ℤ) (ha : 0 ≤ a) (f : ℝ → V) :
    (∫ t, f t ∂paired n a) = (a/2) • f (freq n) + (a/2) • f (-freq n) := by
  unfold paired
  rw [DiscreteLaw.integral (fun _ => div_nonneg ha zero_le_two),Fin.sum_univ_two]
  simp

open scoped Classical in
theorem pair_mass (n : ℤ) (ha : 0 ≤ a) :
    (paired n a).real Set.univ = a := by
  have h := pair_integral n ha (fun _ => (1:ℝ))
  simpa [smul_eq_mul] using h

open scoped Classical in
theorem pair_moment (n : ℤ) (s : ℝ) (ha : 0 ≤ a) :
    (∫ t, profile s t ∂paired n a) = a*profile s (freq n) := by
  rw [pair_integral _ ha]
  simp only [profile,abs_neg,smul_eq_mul]
  ring

open scoped Classical in
theorem admissible.mass {z : Line} (h : admissible M s z) : z.2 ≤ M :=
  (le_mul_of_one_le_right h.1 (le_add_of_nonneg_right (by positivity))).trans h.2

open scoped Classical in
theorem admissible_quiet (s : ℝ) (hm : 0 ≤ M) : admissible M s quiet :=
  ⟨le_rfl,by simpa [quiet] using hm⟩

open scoped Classical in
/-- `axis` is given by `EuclideanSpace.single i 1`. -/
def axis (i : ι) : Fiber ι := EuclideanSpace.single i 1

open scoped Classical in
theorem axis_unit (i : ι) : ‖axis i‖ = 1 := by simp [axis]

open scoped Classical in
/-- `spike` in positive spectral measures realizing each classical line with two equal atoms. -/
def spike (i : ι) {z : Line} (h : admissible M s z) : Spectrum ι M where
  ν := paired z.1 z.2
  finite := pair_finite _ _
  mass := (pair_mass _ h.1).trans_le h.mass
  vector j _ := if j = i then axis i else 0
  strong _ := stronglyMeasurable_const
  normalized := Eventually.of_forall fun _ => by
    rw [sum_eq_single i]
    · simp [axis_unit]
    · intro j _ hj
      simp [hj]
    simp

open scoped Classical in
theorem spike_moment (i : ι) {z : Line} (h : admissible M s z) :
    Moment (spike i h) s :=
  ⟨(pair_law _ h.1).integrable _,(pair_moment z.1 s h.1).le.trans h.2⟩

open scoped Classical in
theorem spike_entry (i : ι) {z : Line} (h : admissible M s z) (t : ℝ) :
    (spike i h).entry i i t = 1 := by
  simp [entry,spike,inner_self_eq_norm_sq_to_K,axis_unit]


end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
