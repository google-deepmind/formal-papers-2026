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

public import Papers.quantum_learning_and_measurement.LearnBridgePlanSweep

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Complete latent record and observable record for a single band
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Plan
open Calibration ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {N L : ℕ}
open Fleet

open scoped Classical in
/-- Fields of `Book` for complete latent record and observable record for a single band: `B`, `T`,
`s`, `δ`, `N`, `J`. -/
structure Book (ι : Type) (M G : ℝ) where
  /-- `Book.B` has type `BinaryDevice`. -/
  B : BinaryDevice
  /-- `Book.T` has type `Tuning M G`. -/
  T : Tuning M G
  /-- `Book.s` has type `ℝ`. -/
  s : ℝ
  /-- `Book.δ` has type `ℝ`. -/
  δ : ℝ
  /-- `Book.N` has type `ℕ`. -/
  N : ℕ
  /-- `Book.J` has type `ℕ`. -/
  J : ℕ

namespace Book

variable (R : Book ι M G)

open scoped Classical in
/-- `tolerance` is given by `Project.quota R.s R.δ R.J ℓ`. -/
def tolerance (ℓ : ℕ) := Project.quota R.s R.δ R.J ℓ

open scoped Classical in
/-- `tests` is given by `Gate.inspection R.B R.s R.δ R.N R.J ℓ`. -/
def tests (ℓ : ℕ) := Gate.inspection R.B R.s R.δ R.N R.J ℓ

open scoped Classical in
/-- `D` is given by `Gate.reportingRule R.B R.s R.δ R.N R.J ℓ`. -/
def D (ℓ : ℕ) := Gate.reportingRule R.B R.s R.δ R.N R.J ℓ

open scoped Classical in
/-- Abbreviation for `Project.BatchData R.B ι R.s (R.tolerance ℓ) ℓ`. -/
abbrev Early (ℓ : ℕ) := Project.BatchData R.B ι R.s (R.tolerance ℓ) ℓ

open scoped Classical in
/-- Abbreviation for `Project.Index ℓ → Sheet ι (R.tests ℓ)`. -/
abbrev Tests (ℓ : ℕ) := Project.Index ℓ → Sheet ι (R.tests ℓ)

open scoped Classical in
/-- Abbreviation for `Project.Index ℓ → (R.D ℓ).Record ι`. -/
abbrev Late (ℓ : ℕ) := Project.Index ℓ → (R.D ℓ).Record ι

open scoped Classical in
/-- Abbreviation for `R.Early ℓ × R.Tests ℓ × R.Late ℓ`. -/
abbrev Draw (ℓ : ℕ) := R.Early ℓ × R.Tests ℓ × R.Late ℓ

open scoped Classical in
/-- Abbreviation for `R.Early ℓ × (Project.Index ℓ → Prop) × R.Late ℓ`. -/
abbrev Transcript (ℓ : ℕ) := R.Early ℓ × (Project.Index ℓ → Prop) × R.Late ℓ

open scoped Classical in
/-- `vacant` is given by `(fun _ _ _ => false,fun _ => False,fun _ => (R.D ℓ).dummy ι)`. -/
def vacant (ℓ : ℕ) : R.Transcript ℓ :=
  (fun _ _ _ => false,fun _ => False,fun _ => (R.D ℓ).dummy ι)

open scoped Classical in
/-- `early` is given by `Project.observeBatch R.B R.T P R.s (R.tolerance ℓ) ℓ`. -/
def early (P : Spectrum ι M) (ℓ : ℕ) := Project.observeBatch R.B R.T P R.s (R.tolerance ℓ) ℓ

open scoped Classical in
/-- `testing` in complete latent record and observable record for a single band. -/
def testing (P : Spectrum ι M) (ℓ : ℕ) : Law (R.Tests ℓ) :=
  independent (Y := fun _ : Project.Index ℓ => Sheet ι (R.tests ℓ))
    (fun i => screen R.B R.T P i.val (R.tests ℓ))

variable [Nonempty ι]

open scoped Classical in
/-- `late` in complete latent record and observable record for a single band. -/
def late (P : Spectrum ι M) (ℓ : ℕ) : Law (R.Late ℓ) :=
  independent (Y := fun _ : Project.Index ℓ => (R.D ℓ).Record ι)
    (fun i => (R.D ℓ).law R.B R.T P i.val)

open scoped Classical in
/-- `prob` in complete latent record and observable record for a single band. -/
def prob (P : Spectrum ι M) (ℓ : ℕ) : Law (R.Draw ℓ) where
  p w := (R.early P ℓ).p w.1 * ((R.testing P ℓ).p w.2.1 * (R.late P ℓ).p w.2.2)
  pos w := mul_nonneg ((R.early P ℓ).pos _) (mul_nonneg ((R.testing P ℓ).pos _)
    ((R.late P ℓ).pos _))
  total := by
    simp only [Fintype.sum_prod_type,← mul_sum,Law.total,mul_one]

open scoped Classical in
theorem prob_avg (P : Spectrum ι M) (ℓ : ℕ) (f : R.Draw ℓ → ℝ) :
    (R.prob P ℓ).avg f = (R.early P ℓ).avg fun x => (R.testing P ℓ).avg fun y =>
      (R.late P ℓ).avg fun z => f (x,y,z) := by
  simp only [prob,Law.avg,Fintype.sum_prod_type,mul_sum,mul_assoc]

open scoped Classical in
theorem last_avg (P : Spectrum ι M) (a : Project.Index ℓ)
    (f : Sheet ι (R.tests ℓ) → (R.D ℓ).Record ι → ℝ) :
    ((R.testing P ℓ).avg fun y => (R.late P ℓ).avg fun z => f (y a) (z a)) =
    (screen R.B R.T P a.val (R.tests ℓ)).avg fun y =>
      ((R.D ℓ).law R.B R.T P a.val).avg (f y) := by
  have h (y : R.Tests ℓ) : ((R.late P ℓ).avg fun z => f (y a) (z a)) =
      ((R.D ℓ).law R.B R.T P a.val).avg (f (y a)) :=
    independent_one (Y := fun _ : Project.Index ℓ => (R.D ℓ).Record ι)
      (fun i => (R.D ℓ).law R.B R.T P i.val) a _
  refine ((R.testing P ℓ).avg_congr h).trans ?_
  exact independent_one (Y := fun _ : Project.Index ℓ => Sheet ι (R.tests ℓ))
    (fun i => screen R.B R.T P i.val (R.tests ℓ)) a
    (fun w => ((R.D ℓ).law R.B R.T P a.val).avg (f w))


end Book

end Plan
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
