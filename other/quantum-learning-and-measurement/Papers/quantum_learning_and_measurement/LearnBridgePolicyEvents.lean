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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineSeparation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Recording selected output events and transporting disjointness through a policy
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Info
open ProductTest

variable {Z I J O : Type} {S : Menu Z} {f : I → O → ℝ} {K : Z → I → ℝ}
    {r N : ℕ}

theorem Policy.observe (P : Policy S f r N K) (e : J → I) :
    Policy S (fun j o => f (e j) o) r N (fun z j => K z (e j)) := by
  induction P with
  | finish o => exact .finish o
  | lottery μ K hi _ ih =>
    exact .lottery μ (fun y z j => K y z (e j)) (fun z j => hi z (e j)) ih
  | step D K _ ih => exact .step D (fun y z j => K y z (e j)) ih
  | cap hr hn _ ih => exact .cap hr hn ih

theorem Policy.disjoint (P : Policy S f r N K) (i j : I)
    (hf : ∀ o, f i o + f j o ≤ 1) (z : Z) : K z i + K z j ≤ 1 := by
  induction P with
  | finish o => exact hf o
  | lottery μ K hi _ ih =>
    rw [← integral_add (hi z i) (hi z j)]
    exact (integral_mono ((hi z i).add (hi z j)) (integrable_const (1:ℝ)) ih).trans_eq
      (by simp)
  | step D K _ ih =>
    rw [← Law.add]
    exact Law.upper _ ih
  | cap _ _ _ ih => exact ih


end Info
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
