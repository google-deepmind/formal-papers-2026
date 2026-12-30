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

public import Papers.quantum_learning_and_measurement.LearnBridgeJointEvolution

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Transporting a controlled evolution through a fixed linear map
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
namespace Volterra
open Probe Series
variable {l b r t : ℝ}
variable [CompleteSpace E] [CompleteSpace H]
  {U : ℝ → Op E} {V : ℝ → Op H}

omit [CompleteSpace H] in
theorem evolve_sum (hu : Generator U a) (hl : l ≤ r) :
    HasSum (fun n => iter U l n r) (evolve U l r) := by
  have hh := (hu.controlled ContinuousLinearMap.norm_id_le hl).hasSum
    (by simp : |(1:ℝ)| ≤ 1)
  simp only [Complex.ofReal_one,one_pow,one_smul,terms] at hh
  exact hh

omit [CompleteSpace H] in
theorem evolve_sum_apply (hu : Generator U a) (hl : l ≤ r) (x : E) :
    HasSum (fun n => iter U l n r x) (evolve U l r x) :=
  (evolve_sum hu hl).mapL (ContinuousLinearMap.apply ℂ E x)

theorem iter_intertwine (hu : Generator U a) (hv : Generator V δ)
    (A : E →L[ℂ] H)
    (h : ∀ t ∈ Set.Ico l r, ∀ x, A (U t x) = V t (A x))
    (x : E) (n : ℕ) :
    A (iter U l n r x) = iter V l n r (A x) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [iter,iter]
    have he := (A.comp (ContinuousLinearMap.apply ℂ E x)).integral_comp_comm
      (hu.integrable l r n)
    have hf := (ContinuousLinearMap.apply ℂ H (A x)).integral_comp_comm (hv.integrable l r n)
    refine he.symm.trans (Eq.trans ?_ hf)
    refine setIntegral_congr_fun measurableSet_Ico fun t ht => ?_
    change A (U t (iter U l n t x)) = V t (iter V l n t (A x))
    rw [h _ ht,ih (r := t)]
    exact fun s hs => h s ⟨hs.1,hs.2.trans ht.2⟩

theorem evolve_intertwine (hu : Generator U a) (hv : Generator V δ)
    (hl : l ≤ r) (A : E →L[ℂ] H)
    (h : ∀ t ∈ Set.Ico l r, ∀ x, A (U t x) = V t (A x))
    (x : E) : A (evolve U l r x) = evolve V l r (A x) := by
  have hh := (evolve_sum_apply hu hl x).mapL A
  simp_rw [iter_intertwine hu hv A h] at hh
  exact hh.unique (evolve_sum_apply hv hl _)

omit [CompleteSpace H] in
theorem evolve_congr {W : ℝ → Op E} (hu : Generator U a) (hw : Generator W δ)
    (hl : l ≤ r) (he : Set.EqOn U W (Set.Ico l r)) :
    evolve U l r = evolve W l r :=
  ContinuousLinearMap.ext fun x => evolve_intertwine hu hw hl (ContinuousLinearMap.id ℂ E)
    (by intro t ht y; rw [he ht]; rfl) x

omit [CompleteSpace H] in
theorem evolve_split (hu : Generator U a) (hl : l ≤ b) (hr : b ≤ r) (x : E) :
    evolve U l r x = evolve U b r (evolve U l b x) := by
  rw [evolve,value_comp hu hl hr (by simp : |(1:ℝ)| ≤ 1)]
  rfl


end Volterra
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
