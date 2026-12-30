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

public import Papers.quantum_learning_and_measurement.LearnBridgeTuning

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The finite menu at each frequency and reconstruction of the signed contrasts
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

namespace Readout

variable {G : ℝ}

open scoped Classical in
/-- Abbreviation for `Bool × Bool`. -/
abbrev Spoke := Bool × Bool
open scoped Classical in
/-- Abbreviation for `Channel ι × Channel ι × Bool × Spoke`. -/
abbrev Station (ι : Type) := Channel ι × Channel ι × Bool × Spoke

open scoped Classical in
/-- `phaseAt` has type `Phase` in the finite menu at each frequency and reconstruction of the
signed contrasts. -/
def phaseAt (q : Spoke) : Phase :=
  let p := if q.1 then Phase.quadrature else Phase.direct
  if q.2 then p.opposite else p

open scoped Classical in
/-- `readComplex` is given by `((f (false,false) - f (false,true) : ℝ) : ℂ) + (↑(f (true,false) -
f (true,true)) : ℂ) * Complex.I`. -/
def readComplex (f : Spoke → ℝ) : ℂ :=
  ((f (false,false) - f (false,true) : ℝ) : ℂ) +
    (↑(f (true,false) - f (true,true)) : ℂ) * Complex.I

open scoped Classical in
theorem read_sub (f g : Spoke → ℝ) :
    readComplex f - readComplex g = readComplex (fun q => f q - g q) := by
  simp only [readComplex,Complex.ofReal_sub]
  ring

open scoped Classical in
theorem read_bound (f : Spoke → ℝ) : ‖readComplex f‖ ≤ ∑ q, |f q| := by
  rw [readComplex,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  linarith [abs_sub (f (false,false)) (f (false,true)),abs_sub (f (true,false)) (f (true,true))]

namespace Tuning
variable (T : Tuning M G) (P Q : Spectrum ι M) (n : ℤ) (a b : Channel ι) {d : ℝ}

open scoped Classical in
/-- `test` is given by `(T.pair z.1 z.2.1).four (modulation n z.1) (modulation n z.2.1) (phaseAt
z.2.2.2) z.2.2.1`. -/
def test (z : Station ι) :=
  (T.pair z.1 z.2.1).four (modulation n z.1) (modulation n z.2.1)
    (phaseAt z.2.2.2) z.2.2.1

open scoped Classical in
/-- `chances` is given by `(T.test n z).probability P`. -/
def chances (z : Station ι) := (T.test n z).probability P

open scoped Classical in
/-- `event` is given by `⟨T.chances P n z,(T.test n z).nonneg_probability P,(T.test n
z).probability_le P⟩`. -/
def event (z : Station ι) : Set.Icc (0:ℝ) 1 :=
  ⟨T.chances P n z,(T.test n z).nonneg_probability P,(T.test n z).probability_le P⟩

open scoped Classical in
/-- `parityValue` is given by `readComplex (fun q => f (a,b,odd,q))`. -/
def parityValue (f : Station ι → ℝ) (a b : Channel ι) (odd : Bool) :=
  readComplex (fun q => f (a,b,odd,q))

open scoped Classical in
/-- `parity` is given by `(modulation n a).contrast (modulation n b) P (T.pair a b).strength odd`.
-/
def parity (odd : Bool) :=
  (modulation n a).contrast (modulation n b) P (T.pair a b).strength odd

open scoped Classical in
theorem parity_exact (odd : Bool) :
    parityValue (T.chances P n) a b odd = T.parity P n a b odd :=
  (T.pair a b).reconstruct (modulation n a) (modulation n b) P odd

open scoped Classical in
theorem chances_diff (z : Station ι) :
    |T.chances P n z - T.chances Q n z| ≤ metric G P Q :=
  (T.test n z).probability_diff P Q

open scoped Classical in
theorem parity_diff (h : ∀ z, |T.chances P n z - T.chances Q n z| ≤ d) (odd : Bool) :
    ‖T.parity P n a b odd - T.parity Q n a b odd‖ ≤ 4*d := by
  rw [← T.parity_exact,← T.parity_exact,parityValue,parityValue,read_sub]
  refine (read_bound _).trans ((sum_le_sum (g := fun _ => d) (fun _ _ => h _)).trans_eq ?_)
  simp [Spoke]


end Tuning
end Readout
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
