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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineDensity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Single-trial and finite lottery constructors for the batch semantics
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Info
open ProductTest Samples

variable {Z I O : Type} {S : Menu Z} {f : I → O → ℝ} {K : Z → I → ℝ}
    {r N k : ℕ} {Y : Type} [Fintype Y]

/-- `batchOne` in single-trial and finite lottery constructors for the batch semantics. -/
def batchOne {P : Z → Law Y} (h : S _ P) : Batch S 1 where
  Ω _ := Y
  finite _ := inferInstance
  law _ := P
  allowed _ := h

theorem Policy.single {P : Z → Law Y} (h : S _ P)
    {Q : Y → Z → I → ℝ} (hq : ∀ y, Policy S f r N (Q y)) :
    Policy S f (r+1) (N+1) (fun z i => (P z).avg (fun y => Q y z i)) := by
  let R := batchOne h
  have hh := Policy.step R (fun y => Q (y 0)) (fun y => hq (y 0))
  rw [Nat.add_comm 1 N] at hh
  have he (z : Z) (i : I) :
      (R.run z).avg (fun y => Q (y 0) z i) = (P z).avg (fun y => Q y z i) :=
    independent_one (fun j => R.law j z) 0 (fun y => Q y z i)
  simp_rw [he] at hh
  exact hh

/-- `drawn` is given by `∑ i, ENNReal.ofReal (P.p i) • Measure.dirac i`. -/
def drawn (P : Law (Fin k)) : Measure (Fin k) :=
  ∑ i, ENNReal.ofReal (P.p i) • Measure.dirac i

instance drawn_prob (P : Law (Fin k)) : IsProbabilityMeasure (drawn P) where
  measure_univ := by
    rw [drawn,sum_apply]
    simp only [smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => P.pos i),P.total,ENNReal.ofReal_one]

theorem drawn_int (P : Law (Fin k)) (g : Fin k → ℝ) :
    (∫ i, g i ∂drawn P) = P.avg g := by
  rw [drawn,integral_finsetSum_measure (fun i _ =>
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)]
  exact sum_congr rfl fun i _ => by
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (P.pos i),smul_eq_mul]

theorem Policy.random (P : Law (Fin k)) {Q : Fin k → Z → I → ℝ}
    (hq : ∀ y, Policy S f r N (Q y)) :
    Policy S f r N (fun z i => P.avg (fun y => Q y z i)) := by
  simp_rw [← drawn_int]
  exact Policy.lottery (drawn P) Q (fun _ _ => integrable_finsetSum_measure.mpr fun i _ =>
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top) hq


end Info
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
