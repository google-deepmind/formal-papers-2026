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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkAllowance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Survey records, selection rule and finite atomic fit
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples

variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0 : ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

variable {R u A : ℝ}

open Wick.Readout
variable {G D : ℝ} {T : Tuning M G} {P Q : Spectrum ι M}

open Bands Spectrum
variable {J ℓ l : ℕ} {S : Finset ℤ} {σ α β C : ℝ}

variable {K N p₀ : ℕ} {η : ℝ}

variable {F : ℤ → Feature ι}

variable {H : ℤ → Feature ι}

variable {a₀ m₀ i₀ : ℕ}

namespace Board
open Issue

variable (d₀ : Board ι M G s)

open scoped Classical in
/-- Abbreviation for `∀ n : d₀.lo, (d₀.slot n).Record ι`. -/
abbrev Early := ∀ n : d₀.lo, (d₀.slot n).Record ι
open scoped Classical in
/-- Abbreviation for `∀ n : d₀.hi, Sheet ι (d₀.stages n)`. -/
abbrev Tests := ∀ n : d₀.hi, Sheet ι (d₀.stages n)
open scoped Classical in
/-- Abbreviation for `∀ n : d₀.hi, (d₀.slot n).Record ι`. -/
abbrev Late := ∀ n : d₀.hi, (d₀.slot n).Record ι

open scoped Classical in
/-- `earlyTable` is given by `if h : n ∈ d₀.lo then (d₀.slot n).guess d₀.device d₀.tune (x ⟨n,h⟩)
else 0`. -/
def earlyTable (x : d₀.Early) (n : ℤ) : Feature ι :=
  if h : n ∈ d₀.lo then (d₀.slot n).guess d₀.device d₀.tune (x ⟨n,h⟩) else 0

open scoped Classical in
theorem earlyTable_lo (x : d₀.Early) (n : d₀.lo) :
    d₀.earlyTable x n = (d₀.slot n).guess d₀.device d₀.tune (x n) := by
  rw [earlyTable,dite_eq_left n.prop]

open scoped Classical in
/-- `Good` is given by `Anchor P s d₀.δ d₀.A d₀.K (d₀.earlyTable x)`. -/
def Good (P : Spectrum ι M) (x : d₀.Early) :=
  Anchor P s d₀.δ d₀.A d₀.K (d₀.earlyTable x)

open scoped Classical in
/-- `billEarly` is given by `∑ n : d₀.lo, (d₀.slot n).price (x n)`. -/
def billEarly (x : d₀.Early) := ∑ n : d₀.lo, (d₀.slot n).price (x n)

open scoped Classical in
/-- `billLate` is given by `∑ n : d₀.hi, (d₀.slot n).price (z n)`. -/
def billLate (z : d₀.Late) := ∑ n : d₀.hi, (d₀.slot n).price (z n)

variable [Nonempty ι]

open scoped Classical in
/-- `survey` in survey records, selection rule and finite atomic fit. -/
def survey (P : Spectrum ι M) : Law d₀.Early :=
  independent (Y := fun n : d₀.lo => (d₀.slot n).Record ι)
    (fun n => (d₀.slot n).law d₀.device d₀.tune P n)

open scoped Classical in
/-- `testing` in survey records, selection rule and finite atomic fit. -/
def testing (P : Spectrum ι M) : Law d₀.Tests :=
  independent (Y := fun n : d₀.hi => Sheet ι (d₀.stages n))
    (fun n => screen d₀.device d₀.tune P n (d₀.stages n))

open scoped Classical in
/-- `last` in survey records, selection rule and finite atomic fit. -/
def last (P : Spectrum ι M) : Law d₀.Late :=
  independent (Y := fun n : d₀.hi => (d₀.slot n).Record ι)
    (fun n => (d₀.slot n).law d₀.device d₀.tune P n)

open scoped Classical in
/-- `anchorFit` is given by `chooseAnchor d₀.mass s d₀.δ d₀.A d₀.K (d₀.earlyTable x)`. -/
def anchorFit (x : d₀.Early) :=
  chooseAnchor d₀.mass s d₀.δ d₀.A d₀.K (d₀.earlyTable x)

open scoped Classical in
/-- `reference` is given by `base (d₀.anchorFit x).val s n`. -/
def reference (x : d₀.Early) (n : ℤ) := base (d₀.anchorFit x).val s n

open scoped Classical in
/-- `billTests` is given by `∑ n : d₀.hi, sweepCost d₀.device d₀.tune (d₀.thresholdAt n)
(d₀.reference x n) (y n)`. -/
def billTests (x : d₀.Early) (y : d₀.Tests) :=
  ∑ n : d₀.hi, sweepCost d₀.device d₀.tune (d₀.thresholdAt n) (d₀.reference x n) (y n)

open scoped Classical in
/-- `total` is given by `d₀.billEarly x + d₀.billTests x y + d₀.billLate z`. -/
def total (x : d₀.Early) (y : d₀.Tests) (z : d₀.Late) :=
  d₀.billEarly x + d₀.billTests x y + d₀.billLate z

open scoped Classical in
/-- `selected` is given by `decideMode d₀.device d₀.tune (d₀.thresholdAt n) (d₀.reference x n) w
((d₀.slot n).guess d₀.device d₀.tune y)`. -/
def selected (x : d₀.Early) (n : ℤ) (w : Sheet ι (d₀.stages n))
    (y : (d₀.slot n).Record ι) :=
  decideMode d₀.device d₀.tune (d₀.thresholdAt n) (d₀.reference x n) w
    ((d₀.slot n).guess d₀.device d₀.tune y)

open scoped Classical in
/-- `table` is given by `if h : n ∈ d₀.hi then d₀.selected x n (y ⟨n,h⟩) (z ⟨n,h⟩) else
d₀.earlyTable x n`. -/
def table (x : d₀.Early) (y : d₀.Tests) (z : d₀.Late) (n : ℤ) : Feature ι :=
  if h : n ∈ d₀.hi then d₀.selected x n (y ⟨n,h⟩) (z ⟨n,h⟩) else d₀.earlyTable x n

open scoped Classical in
/-- `fit` is given by `matchModel d₀.mass s d₀.δ d₀.A C d₀.K d₀.J (2*d₀.j) (d₀.earlyTable x)
(d₀.table x y z)`. -/
def fit (C : ℝ) (x : d₀.Early) (y : d₀.Tests) (z : d₀.Late) : Model ι M s :=
  matchModel d₀.mass s d₀.δ d₀.A C d₀.K d₀.J (2*d₀.j) (d₀.earlyTable x) (d₀.table x y z)

omit [Nonempty ι] in
open scoped Classical in
theorem table_hi (x : d₀.Early) (y : d₀.Tests) (z : d₀.Late) (n : d₀.hi) :
    d₀.table x y z n = d₀.selected x n (y n) (z n) := by
  rw [table,dite_eq_left n.prop]

omit [Nonempty ι] in
open scoped Classical in
theorem table_lo (x : d₀.Early) (y : d₀.Tests) (z : d₀.Late) (n : d₀.lo) :
    d₀.table x y z n = d₀.earlyTable x n := by
  rw [table,dite_eq_right (d₀.disjoint n)]

open scoped Classical in
theorem fitted (hp : Moment P s) (hc : 0 ≤ C) {x : d₀.Early} {y : d₀.Tests} {z : d₀.Late}
    (hg : d₀.Good P x) (hl : loss P (2 * d₀.j) d₀.J (d₀.table x y z) ≤ C * d₀.δ ^ (2 * d₀.j)) :
    Wick.During.distance G P (d₀.fit C x y z).val ≤
      amplification ι M G s d₀.A C (2*d₀.j) * d₀.δ :=
  predict G d₀.mass hp d₀.layout hg hl d₀.power d₀.threshold hc


end Board
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
