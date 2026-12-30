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

public import Papers.quantum_learning_and_measurement.LearnBridgeBranches

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Microscopic couplings and vectors with time-ordered field insertions
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n : ℕ} {T a δ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Abbreviation for `Fin n → Fin 3`. -/
abbrev Letters (n : ℕ) := Fin n → Fin 3

/-- Fields of `Bath` for microscopic couplings and vectors with time-ordered field insertions:
`e`, `unit`, `field`, `hermitian`, `bochner`, `bound`. -/
structure Bath (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (a : ℝ) where
  /-- `Bath.e` has type `E`. -/
  e : E
  /-- `Bath.unit` has type `‖e‖ = 1`. -/
  unit : ‖e‖ = 1
  /-- `Bath.field` has type `Fin 3 → ℝ → E →L[ℂ] E`. -/
  field : Fin 3 → ℝ → E →L[ℂ] E
  /-- `Bath.hermitian` has type `∀ j t u v, inner ℂ (field j t u) v = inner ℂ u (field j t v)`.
  -/
  hermitian : ∀ j t u v, inner ℂ (field j t u) v = inner ℂ u (field j t v)
  /-- `Bath.bochner` has type `∀ j, StronglyMeasurable (field j)`. -/
  bochner : ∀ j, StronglyMeasurable (field j)
  /-- `Bath.bound` has type `∀ j t, ‖field j t‖ ≤ a`. -/
  bound : ∀ j t, ‖field j t‖ ≤ a

namespace Bath

variable (M : Bath E a)

/-- `couplings` is given by `fun i => M.field (J i)`. -/
def couplings (J : Letters n) : TimeOps n E := fun i => M.field (J i)

theorem couplings_limited (J : Letters n) : Limited (M.couplings J) a :=
  fun i => M.bound (J i)

theorem couplings_strong (J : Letters n) : StrongOps (M.couplings J) := by
  intro i v
  have hc : Continuous (fun A : E →L[ℂ] E => A v) := by fun_prop
  exact hc.comp_stronglyMeasurable (M.bochner (J i))

/-- `insertions` is given by `List.ofFn fun i => M.field (J i) (t i)`. -/
def insertions (J : Letters n) (t : Times n) :=
  List.ofFn fun i => M.field (J i) (t i)

/-- `evolve` is given by `(M.insertions J t).foldl (fun v A => A v) M.e`. -/
def evolve (J : Letters n) (t : Times n) : E :=
  (M.insertions J t).foldl (fun v A => A v) M.e

/-- `moment` is given by `inner ℂ (M.evolve K x.1) (M.evolve J x.2)`. -/
def moment (K : Letters q) (J : Letters p) (x : Times q × Times p) :=
  inner ℂ (M.evolve K x.1) (M.evolve J x.2)

theorem ofFn_act (J : Letters n) (t : Times n) (w : E) :
    act (M.couplings J) w t =
      (M.insertions J t).foldr (fun A v => A v) w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [act, insertions, List.ofFn_succ, List.foldr_cons]
    exact congrArg (M.field (J 0) (t 0)) (ih (Fin.tail J) (Fin.tail t))

theorem transfer (J : Letters n) (t : Times n) (u v : E) :
    inner ℂ u ((M.insertions J t).foldr (fun A w => A w) v) =
      inner ℂ ((M.insertions J t).foldl (fun w A => A w) u) v := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    unfold insertions
    rw [List.ofFn_succ, List.foldr_cons, List.foldl_cons, ← M.hermitian]
    exact ih (Fin.tail J) (Fin.tail t) _

end Bath

theorem reverse_ofFn {α : Type*} (f : Fin n → α) :
    List.ofFn (fun i => f i.rev) = (List.ofFn f).reverse := by
  apply List.ext_getElem
  · simp
  intro i h₁ h₂
  rw [List.getElem_ofFn, List.getElem_reverse, List.getElem_ofFn]
  congr 1
  ext
  simp
  omega


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
