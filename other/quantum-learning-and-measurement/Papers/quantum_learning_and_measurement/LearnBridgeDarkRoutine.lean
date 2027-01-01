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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkSchedule

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Cost-aware batch routines and hard truncation before overspending
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

namespace Fleet

open Info ProductTest Samples


variable {Z X Y W A I J O : Type} {S : Menu Z} {k r m N : ℕ}

open scoped Classical in
/-- Abbreviation for `Z → (X → ℕ → ℝ) → ℝ`. -/
abbrev Eval (Z X : Type) := Z → (X → ℕ → ℝ) → ℝ

open scoped Classical in
/-- `ret` is given by `fun _ f => f x 0`. -/
def ret (x : X) : Eval Z X := fun _ f => f x 0

open scoped Classical in
/-- `bindBatch` is given by `fun z f => (D.run z).avg fun y => K y z (fun x n => f x
(D.count+n))`. -/
def bindBatch (D : Schedule S) (K : D.Record → Eval Z X) : Eval Z X :=
  fun z f => (D.run z).avg fun y => K y z (fun x n => f x (D.count+n))

open scoped Classical in
/-- Routine in cost-aware batch routines and hard truncation before overspending. -/
inductive Routine (S : Menu Z) : ℕ → Eval Z X → Prop
  | now (x : X) : Routine S 0 (ret x)
  | wait {r : ℕ} (D : Schedule S) (K : D.Record → Eval Z X)
      (h : ∀ y, Routine S r (K y)) : Routine S (r+1) (bindBatch D K)

namespace Routine
variable {K : Eval Z X}

open scoped Classical in
theorem constant (h : Routine S r K) (z : Z) (a : ℝ) : K z (fun _ _ => a) = a := by
  induction h with
  | now => rfl
  | wait D K _ ih =>
    exact ((D.run z).avg_congr ih).trans (Law.const _ _)

open scoped Classical in
theorem comm [Fintype Y] (h : Routine S r K) (z : Z) (L : Law Y)
    (f : X → ℕ → Y → ℝ) :
    K z (fun x n => L.avg (f x n)) = L.avg fun y => K z (fun x n => f x n y) := by
  induction h generalizing f with
  | now => rfl
  | wait D K _ ih =>
    refine ((D.run z).avg_congr (fun y => ih y
      (fun x n w => f x (D.count+n) w))).trans ?_
    exact Law.comm _ _ _

open scoped Classical in
theorem truncate (h : Routine S r K) (f : I → O → ℝ) (fail : O)
    (read : X → ℕ → O) (N : ℕ) :
    Policy S f r N (fun z i => K z (fun x n => f i (if N < n then fail else read x n))) := by
  induction h generalizing read N with
  | now x =>
    simpa only [ret,Nat.not_lt_zero,ite_false] using
      (Policy.cap (S := S) (f := f) le_rfl (Nat.zero_le N) (Policy.finish (read x 0)))
  | @wait r D K ht ih =>
    by_cases he : N < D.count
    · have hh (z : Z) (i : I) : bindBatch D K z
          (fun x n => f i (if N < n then fail else read x n)) = f i fail := by
        simp only [bindBatch,show ∀ n, N < D.count + n from
          fun n => Nat.lt_of_lt_of_le he (Nat.le_add_right _ _),ite_true]
        exact ((D.run z).avg_congr (fun y => (ht y).constant z (f i fail))).trans (Law.const _ _)
      simp_rw [hh]
      exact Policy.cap (Nat.zero_le _) (Nat.zero_le _) (Policy.finish fail)
    have hn := le_of_not_gt he
    let Q := fun y : D.batch.Record => fun z i =>
      K (D.convertRecord y) z (fun x n =>
        f i (if N - D.count < n then fail else read x (D.count+n)))
    have hq : ∀ y, Policy S f r (N-D.count) (Q y) :=
      fun y => ih (D.convertRecord y) (fun x n => read x (D.count+n)) _
    have hh := Policy.step D.batch Q hq
    rw [Nat.add_sub_of_le hn] at hh
    refine Eq.mp (congrArg (Policy S f (r+1) N) ?_) hh
    funext z i
    refine (D.batch_run z (fun y => K y z (fun x n =>
      f i (if N - D.count < n then fail else read x (D.count+n))))).trans ?_
    simp only [bindBatch,show ∀ n, N-D.count < n ↔ N < D.count+n by intro; omega]


end Routine
end Fleet
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
