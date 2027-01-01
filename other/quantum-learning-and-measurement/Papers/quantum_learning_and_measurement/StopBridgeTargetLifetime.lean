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

public import Papers.quantum_learning_and_measurement.StopBridgeBinaryConfidence

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
namespace Transcript

variable {X Y : Type} [Fintype X] [Fintype Y]
    {P Q : X → ℝ} {R S : Y → ℝ} {p q d η : ℝ}

/-- Fields of `Horizon` for the companion construction: `mass`, `pass`, `nonneg`, `included`,
`total`. -/
structure Horizon where
  /-- `Horizon.mass` has type `ℕ → ℝ`. -/
  mass : ℕ → ℝ
  /-- `Horizon.pass` has type `ℕ → ℝ`. -/
  pass : ℕ → ℝ
  /-- `Horizon.nonneg` has type `∀ n, 0 ≤ pass n`. -/
  nonneg : ∀ n, 0 ≤ pass n
  /-- `Horizon.included` has type `∀ n, pass n ≤ mass n`. -/
  included : ∀ n, pass n ≤ mass n
  /-- `Horizon.total` has type `HasSum mass 1`. -/
  total : HasSum mass 1

namespace Horizon
variable (T : Horizon)

/-- `approval` is given by `∑' n, T.pass n`. -/
def approval := ∑' n, T.pass n
/-- `accepted` is given by `∑ n ∈ range (N+1), T.pass n`. -/
def accepted (N : ℕ) := ∑ n ∈ range (N+1), T.pass n
/-- `consumed` is given by `∑' n, (min n N:ℕ) * T.mass n`. -/
def consumed (N : ℕ) := ∑' n, (min n N:ℕ) * T.mass n
/-- `mean` is given by `∑' n : ℕ, (n:ℝ) * T.mass n`. -/
def mean := ∑' n : ℕ, (n:ℝ) * T.mass n
/-- `finite` is given by `Summable fun n : ℕ => (n:ℝ) * T.mass n`. -/
def finite := Summable fun n : ℕ => (n:ℝ) * T.mass n

theorem mass_nonneg (n : ℕ) : 0 ≤ T.mass n := (T.nonneg n).trans (T.included n)

theorem pass_summable : Summable T.pass :=
  Summable.of_nonneg_of_le T.nonneg T.included T.total.summable

theorem approval_mem : T.approval ∈ Set.Icc (0:ℝ) 1 :=
  ⟨tsum_nonneg T.nonneg, (T.pass_summable.tsum_le_tsum T.included
    T.total.summable).trans_eq T.total.tsum_eq⟩

theorem accepted_le (N : ℕ) : T.accepted N ≤ T.approval :=
  T.pass_summable.sum_le_tsum _ fun n _ => T.nonneg n

theorem accepted_mem (N : ℕ) : T.accepted N ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sum_nonneg fun n _ => T.nonneg n,(T.accepted_le N).trans T.approval_mem.2⟩

theorem accepted_limit : Tendsto T.accepted atTop (𝓝 T.approval) :=
  T.pass_summable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem consumed_summable (N : ℕ) :
    Summable fun n => (min n N:ℕ) * T.mass n :=
  Summable.of_nonneg_of_le
    (fun n => mul_nonneg (Nat.cast_nonneg _) (T.mass_nonneg n))
    (fun n => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right n N)) (T.mass_nonneg n))
    (T.total.summable.mul_left (N:ℝ))

theorem consumed_nonneg (N : ℕ) : 0 ≤ T.consumed N :=
  tsum_nonneg fun n => mul_nonneg (Nat.cast_nonneg _) (T.mass_nonneg n)

theorem consumed_le (h : T.finite) (N : ℕ) : T.consumed N ≤ T.mean :=
  (T.consumed_summable N).tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left n N)) (T.mass_nonneg n)) h

theorem mean_nonneg (h : T.finite) : 0 ≤ T.mean :=
  (T.consumed_nonneg 0).trans (T.consumed_le h 0)

end Horizon
end Transcript
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
