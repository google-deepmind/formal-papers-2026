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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkParallel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Sharing the first batch with a source of later decisions
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

namespace Fleet

open Info ProductTest Samples


variable {Z X Y W A I J O : Type} {S : Menu Z} {k r m N : ℕ}

open scoped Classical in
/-- `Shared` is given by `∃ (D : Schedule S) (Q : A → D.Record → Eval Z X), (∀ a y, Routine S r (Q
a y)) ∧ ∀ a, K a = bindBatch D (Q a)`. -/
def Shared (S : Menu Z) (r : ℕ) (K : A → Eval Z X) :=
  ∃ (D : Schedule S) (Q : A → D.Record → Eval Z X),
    (∀ a y, Routine S r (Q a y)) ∧ ∀ a, K a = bindBatch D (Q a)

open scoped Classical in
theorem Routine.one {K : Eval Z X} (h : Routine S 1 K) :
    ∃ (D : Schedule S) (g : D.Record → X), K = bindBatch D (fun y => ret (g y)) := by
  cases h with
  | wait D K ht =>
    have he (y : D.Record) : ∃ x : X, K y = ret x := by
      generalize hh : K y = W
      have h := hh ▸ ht y
      cases h with
      | now x => exact ⟨x,rfl⟩
    choose g hg using he
    exact ⟨D,g,congrArg (bindBatch D) (funext hg)⟩

namespace Shared
variable {K : A → Eval Z X} {L : A → Eval Z Y}

open scoped Classical in
theorem run (h : Shared S r K) (a : A) : Routine S (r+1) (K a) := by
  obtain ⟨D,Q,ht,he⟩ := h
  rw [he]
  exact Routine.wait D _ (ht a)

open scoped Classical in
theorem fixed {Q : Eval Z X} (h : Routine S (r + 1) Q) : Shared S r (fun _ : A => Q) := by
  cases h with
  | wait D K ht => exact ⟨D,fun _ => K,fun _ => ht,fun _ => rfl⟩

open scoped Classical in
theorem pure (S : Menu Z) (r : ℕ) (x : A → X) : Shared S r (fun a => ret (x a)) := by
  refine ⟨idle S,fun a _ => ret (x a),fun a _ => Routine.point _ _ _,fun a => ?_⟩
  funext z f
  simp only [bindBatch,ret,idle_count,Law.const]

open scoped Classical in
theorem mapped (h : Shared S r K) (g : A → X → Y) :
    Shared S r (fun a => mapOut (K a) (g a)) := by
  obtain ⟨D,Q,ht,he⟩ := h
  exact ⟨D,fun a y => mapOut (Q a y) (g a),fun a y => (ht a y).mapped (g a),
    fun a => by dsimp only; rw [he,bind_map]⟩

open scoped Classical in
theorem parallel (h : Shared S r K) (l : Shared S r L) :
    Shared S r (fun a => both (K a) (L a)) := by
  obtain ⟨D,Q,ht,he⟩ := h
  obtain ⟨E,R,hu,hf⟩ := l
  refine ⟨D.pair E,fun a w => both (Q a (D.undouble E w).1) (R a (D.undouble E w).2),
    fun a w => (ht _ _).parallel (hu _ _),fun a => ?_⟩
  dsimp only
  rw [he,hf,bind_both _ _ _ _ (ht a)]

open scoped Classical in
theorem attach (h : Shared S r K) {P : Eval Z A} (hp : Routine S 1 P) :
    Routine S (r+1) (fun z f => P z (fun a n =>
      K a z (fun x m => f (a,x) (n+m)))) := by
  obtain ⟨D,Q,ht,he⟩ := h
  obtain ⟨E,g,rfl⟩ := hp.one
  let R := fun w : (E.pair D).Record =>
    let a := g (E.undouble D w).1
    mapOut (Q a (E.undouble D w).2) (fun x => (a,x))
  have hr : Routine S (r+1) (bindBatch (E.pair D) R) :=
    Routine.wait _ _ fun w => (ht _ _).mapped _
  refine Eq.mp (congrArg (Routine S (r+1)) ?_) hr
  funext z f
  refine (E.pair_run D z (fun u v => Q (g u) v z
    (fun x n => f (g u,x) ((E.pair D).count + n)))).trans ?_
  simp only [bindBatch,ret,he,add_zero,Schedule.pair_count,add_assoc]


end Shared
end Fleet
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
