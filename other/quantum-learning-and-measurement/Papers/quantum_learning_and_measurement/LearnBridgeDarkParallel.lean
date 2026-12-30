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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkRoutine

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Combining disjoint programs without spending extra rounds
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

namespace Fleet

open Info ProductTest Samples


variable {Z X Y W A I J O : Type} {S : Menu Z} {k r m N : ℕ}

open scoped Classical in
/-- `mapOut` is given by `fun z f => K z (fun x n => f (g x) n)`. -/
def mapOut (K : Eval Z X) (g : X → Y) : Eval Z Y :=
  fun z f => K z (fun x n => f (g x) n)

open scoped Classical in
/-- `both` is given by `fun z f => K z (fun x n => L z (fun y m => f (x,y) (n+m)))`. -/
def both (K : Eval Z X) (L : Eval Z Y) : Eval Z (X × Y) :=
  fun z f => K z (fun x n => L z (fun y m => f (x,y) (n+m)))

open scoped Classical in
/-- `idle` in combining disjoint programs without spending extra rounds. -/
def idle (S : Menu Z) : Schedule S where
  index := Empty
  finite := inferInstance
  law := Empty.elim
  allowed := fun i => Empty.elim i

open scoped Classical in
theorem idle_count : (idle S).count = 0 := Fintype.card_empty

open scoped Classical in
theorem bind_map (D : Schedule S) (K : D.Record → Eval Z X) (g : X → Y) :
    mapOut (bindBatch D K) g = bindBatch D (fun u => mapOut (K u) g) := rfl

open scoped Classical in
theorem bind_both (D E : Schedule S) (K : D.Record → Eval Z X) (L : E.Record → Eval Z Y)
    (hk : ∀ y, Routine S r (K y)) :
    both (bindBatch D K) (bindBatch E L) = bindBatch (D.pair E)
      (fun w => both (K (D.undouble E w).1) (L (D.undouble E w).2)) := by
  funext z f
  refine Eq.trans ?_ (D.pair_run E z (fun u v =>
    both (K u) (L v) z (fun x n => f x ((D.pair E).count + n)))).symm
  refine (D.run z).avg_congr fun u => ?_
  refine ((hk u).comm z (E.run z) (fun x n v =>
    L v z (fun y m => f (x,y) ((D.count+n)+(E.count+m))))).trans ?_
  simp only [both,Schedule.pair_count,add_assoc,add_left_comm,add_comm]

namespace Routine
variable {K : Eval Z X} {L : Eval Z Y}

open scoped Classical in
theorem mapped (h : Routine S r K) (g : X → Y) : Routine S r (mapOut K g) := by
  induction h with
  | now x => exact now (g x)
  | wait D K _ ih => exact wait D (fun u => mapOut (K u) g) ih

open scoped Classical in
theorem parallel (h : Routine S r K) (l : Routine S r L) : Routine S r (both K L) := by
  induction h generalizing L with
  | now x =>
    cases l with
    | now y => exact now (x,y)
  | wait D K hk ih =>
    cases l with
    | wait E L hl =>
      rw [bind_both D E K L hk]
      exact wait _ _ (fun w => ih _ (hl _))

open scoped Classical in
theorem pad (h : Routine S r K) : Routine S (r+1) K := by
  have he : bindBatch (idle S) (fun _ => K) = K := by
    funext z f
    simp only [bindBatch,idle_count,zero_add,Law.const]
  exact he ▸ wait (idle S) (fun _ => K) (fun _ => h)

open scoped Classical in
theorem delay (h : Routine S r K) (hr : r ≤ m) : Routine S m K := by
  induction hr with
  | refl => exact h
  | step _ ih => exact ih.pad

open scoped Classical in
theorem point (S : Menu Z) (r : ℕ) (x : X) : Routine S r (ret x) :=
  (now x).delay (Nat.zero_le _)


end Routine
end Fleet
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
