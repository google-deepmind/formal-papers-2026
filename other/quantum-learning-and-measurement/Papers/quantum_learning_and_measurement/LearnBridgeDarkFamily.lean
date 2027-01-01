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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkRefresh

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Synchronous execution of a finite family with dependent record types
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

namespace Fleet

open Info ProductTest Samples


variable {Z X Y W A I J O : Type} {S : Menu Z} {k r m N : ℕ}
variable [Fintype I] [DecidableEq I] {U V : I → Type} [∀ i, Fintype (U i)]
open Function

open scoped Classical in
/-- `restrict` is given by `if i ∈ R then w i else v i`. -/
def restrict (R : Finset I) (v w : ∀ i, V i) (i : I) : V i :=
  if i ∈ R then w i else v i

open scoped Classical in
/-- `group` is given by `fun z f => (independent (fun i => P i z)).avg fun w => f (restrict R v
(fun i => read a i (w i))) (∑ i ∈ R, cost a i (w i))`. -/
def group (R : Finset I) (v : ∀ i, V i)
    (P : ∀ i, Z → Law (U i)) (read : A → ∀ i, U i → V i)
    (cost : A → ∀ i, U i → ℕ) (a : A) : Eval Z (∀ i, V i) :=
  fun z f => (independent (fun i => P i z)).avg fun w =>
    f (restrict R v (fun i => read a i (w i))) (∑ i ∈ R, cost a i (w i))

open scoped Classical in
theorem group_insert (R : Finset I) (v : ∀ i, V i)
    (P : ∀ i, Z → Law (U i)) (read : A → ∀ i, U i → V i)
    (cost : A → ∀ i, U i → ℕ) (a : A) (i : I) (hi : i ∉ R) :
    group (insert i R) v P read cost a = mapOut
      (both (fun z f => (P i z).avg fun x => f (read a i x) (cost a i x))
        (group R v P read cost a)) (fun y => update y.2 i y.1) := by
  funext z f
  refine (refresh_if (fun i => P i z) i
    (fun w => f (restrict (insert i R) v (fun j => read a j (w j)))
      (∑ j ∈ insert i R, cost a j (w j)))
    (fun x w => f (update (restrict R v (fun j => read a j (w j))) i (read a i x))
      (cost a i x + ∑ j ∈ R, cost a j (w j))) ?_).symm
  intro x w
  rw [sum_insert hi,update_self]
  congr 1
  · funext j
    by_cases he : j = i
    · subst j
      simp [restrict]
    simp [restrict,he]
  congr 1
  exact sum_congr rfl fun j hj => by
    rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]

open scoped Classical in
theorem Shared.family (v : ∀ i, V i)
    (P : ∀ i, Z → Law (U i)) (read : A → ∀ i, U i → V i)
    (cost : A → ∀ i, U i → ℕ)
    (h : ∀ i, Shared S r (fun a z f => (P i z).avg fun x =>
      f (read a i x) (cost a i x))) :
    Shared S r (fun a z f => (independent (fun i => P i z)).avg fun w =>
      f (fun i => read a i (w i)) (∑ i, cost a i (w i))) := by
  have hh (R : Finset I) : Shared S r (group R v P read cost) := by
    induction R using Finset.induction_on with
    | empty =>
      have he : group ∅ v P read cost = (fun _ => ret v) := by
        funext a z f
        have hh (w : ∀ i, V i) : restrict ∅ v w = v := by funext i; simp [restrict]
        simp [group,hh,Law.const,ret]
      rw [he]
      exact Shared.pure S r (fun _ => v)
    | @insert i R hi ih =>
      have he := ((h i).parallel ih).mapped (fun _ y => update y.2 i y.1)
      exact Eq.mp (congrArg (Shared S r)
        (funext fun a => (group_insert R v P read cost a i hi).symm)) he
  have hu (w : ∀ i, V i) : restrict univ v w = w := by funext i; simp [restrict]
  refine Eq.mp (congrArg (Shared S r) ?_) (hh univ)
  funext a z f
  simp only [group,hu]


end Fleet
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
