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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkInput

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# All ordered moments and controlled outputs agree before averaging
-/

open Finset Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Control.Counterexample

open Spin Mesh Probe
variable {T t : ℝ} {q p n : ℕ}

theorem fold_zero (L : List (Op Space)) :
    L.foldl (fun v A => A v) 0 = 0 := by
  induction L with
  | nil => rfl
  | cons A L ih => rw [List.foldl_cons,map_zero,ih]

theorem same_word (K : Letters n) {x : Times n} (hx : StrictMono x) :
    (model T true).evolve K x = (model T false).evolve K x := by
  cases n with
  | zero => rfl
  | succ n =>
    by_cases h : x 0 < T/2
    · have hz (f : Bool) : (model T f).evolve K x = 0 := by
        change ((model T f).insertions K x).foldl (fun v A => A v) initial = 0
        rw [Bath.insertions,List.ofFn_succ,List.foldl_cons,early_dark f h,fold_zero]
      rw [hz,hz]
    have he : (model T true).insertions K x = (model T false).insertions K x := by
      exact congrArg List.ofFn (funext fun i =>
        late_same ((le_of_not_gt h).trans (hx.monotone (Fin.zero_le i))) (K i))
    rw [Bath.evolve,Bath.evolve,he]
    rfl

theorem same_gap (T : ℝ) (K : Letters q) (J : Letters p) :
    gap T (model T true) (model T false) K J = 0 := by
  unfold gap
  refine (setIntegral_congr_fun ((simplex_measurable _ _).prod (simplex_measurable _ _))
    (f := fun x => ‖(model T true).moment K J x - (model T false).moment K J x‖)
    (g := fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
  intro x hx
  simp only [Bath.moment,same_word K hx.1.2,same_word J hx.2.2,sub_self,norm_zero]

theorem same_control (hT : 0 < T) : dyson T (model T true) (model T false) = 0 := by
  refine le_antisymm (ge_of_tendsto' (tailError_limit 1 T) (fun n => ?_))
    (dyson_nonneg zero_lt_one hT.le _ _)
  have h := dyson_truncation zero_lt_one hT.le (model T true) (model T false) n
  simpa [partialGap,orderGap,same_gap] using h

theorem same_spin (hT : 0 < T) : oneBit T (model T true) (model T false) = 0 :=
  (dyson_eq_zero_iff zero_lt_one hT _ _).mp (same_control hT)


end QuantumLearning.Control.Counterexample
end

end Papers.quantum_learning_and_measurement
