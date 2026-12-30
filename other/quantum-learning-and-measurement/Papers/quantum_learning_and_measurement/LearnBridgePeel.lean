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

public import Papers.quantum_learning_and_measurement.LearnBridgeCube
public import Papers.quantum_learning_and_measurement.LearnBridgeAmbient

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Separating a scalar test at the left endpoint
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest

variable {n : ℕ} {X : Fin n → Type*} [∀ i, Fintype (X i)] {P : ∀ i, Law (X i)}
  {c : ℝ}

theorem one_test {Y : Fin 1 → Type*} {g : (∀ i, Y i) → ℝ}
    (hg : ∀ y, |g y| ≤ 1) :
    ∃ f : ∀ i, Y i → ℝ, (∀ i x, |f i x| ≤ 1) ∧ test f = g := by
  let f : ∀ i, Y i → ℝ :=
    Fin.cons (fun x => g (Fin.cons x (fun i => Fin.elim0 i))) (fun i => Fin.elim0 i)
  refine ⟨f, ?_, ?_⟩
  · intro i x
    have hi : i = 0 := by omega
    subst i
    exact hg _
  · funext y
    rw [test, Fin.prod_univ_one]
    change g (Fin.cons (y 0) (fun i => Fin.elim0 i)) = g y
    congr 1
    funext i
    have hi : i = 0 := by omega
    subst i
    rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section
variable {Y : Fin (n + 1) → Type*} [∀ i, Fintype (Y i)] {Q : ∀ i, Law (Y i)}
  {F : (∀ i, Y i) → ℝ} {a : Y 0 → E} {b : (∀ i : Fin n, Y i.succ) → E}

theorem split_energy (Q : ∀ i, Law (Y i))
    (h : ∀ x y, F (Fin.cons x y) = ⟪a x, b y⟫) :
    (cube Q).avg (fun z => (F z)^2) = energy (Q 0) (cube (fun i : Fin n => Q i.succ)) a b := by
  rw [cube_cons]
  simp_rw [h]
  rfl

theorem Tested.peel (ht : Tested Q F c)
    (h : ∀ x y, F (Fin.cons x y) = ⟪a x, b y⟫)
    {f : Y 0 → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    Tested (fun i : Fin n => Q i.succ) (fun y => ⟪vector (Q 0) a f,b y⟫) c := by
  intro g hg
  have hh := ht.cons hf hg
  simp_rw [h] at hh
  rw [Law.comm] at hh
  refine le_trans ?_ hh
  apply Law.mono
  intro y
  dsimp only
  rw [vector_inner, ← Law.right]
  apply le_of_eq
  apply Law.avg_congr
  intro x
  ring

end

theorem Tested.bilinear {Y : Fin 2 → Type*} [∀ i, Fintype (Y i)] {Q : ∀ i, Law (Y i)}
    {F : (∀ i, Y i) → ℝ} {a : Y 0 → E} {b : (∀ i : Fin 1, Y i.succ) → E}
    (ht : Tested Q F c) (h : ∀ x y, F (Fin.cons x y) = ⟪a x,b y⟫)
    (ha : ∀ x, ‖a x‖ ≤ 1) (hb : ∀ y, ‖b y‖ ≤ 1) :
    (cube Q).avg (fun z => (F z)^2) ≤ Real.exp 1 * c := by
  rw [split_energy Q h]
  apply ProductTest.bilinear _ _ ha hb
  intro f g hf hg
  obtain ⟨g', hg', rfl⟩ := one_test hg
  have hh := ht.cons hf hg'
  simp_rw [h] at hh
  exact hh


end QuantumLearning.ProductTest
end

end Papers.quantum_learning_and_measurement
