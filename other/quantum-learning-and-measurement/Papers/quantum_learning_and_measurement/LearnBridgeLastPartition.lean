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

public import Papers.quantum_learning_and_measurement.LearnBridgeLastDomain

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Partition of the two time simplexes, excluding ties
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}
namespace LastTime

variable {x : Times q} {y : Times p} {t : ℝ}

theorem no_ties (q p : ℕ) :
    ∀ᵐ z : Times q × Times p, ∀ i j, z.1 i ≠ z.2 j := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  have hm : MeasurableSet {z : Times q × Times p | z.1 i ≠ z.2 j} :=
    (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply j).comp measurable_snd)).compl
  refine (Measure.ae_prod_iff_ae_ae hm).mpr (Filter.Eventually.of_forall fun u => ?_)
  filter_upwards [off_endpoint (u i) p] with v hv
  exact (hv j).symm

theorem has_latest (hn : 1 ≤ q + p) (h : ∀ i j, x i ≠ y j) :
    latest x y ∨ latest y x := by
  let f := Sum.elim x y
  let i : Fin q ⊕ Fin p := (orderIndex q p).symm ⟨0,hn⟩
  obtain ⟨l,_,hl⟩ := exists_max_image univ f ⟨i,mem_univ _⟩
  cases l with
  | inl l =>
    exact Or.inl ⟨l, fun j => lt_of_le_of_ne (hl (.inr j) (mem_univ _)) (h l j).symm⟩
  | inr l =>
    exact Or.inr ⟨l, fun j => lt_of_le_of_ne (hl (.inl j) (mem_univ _)) (h j l)⟩

theorem leading_disjoint (T : ℝ) (q p : ℕ) :
    Disjoint (leading T q p) (trailing T q p) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨_,i,hi⟩ ⟨_,j,hj⟩
  exact (hi j).not_ge (hj i).le

theorem leading_ae (T : ℝ) (hn : 1 ≤ q + p) :
    (simplex T q ×ˢ simplex T p) =ᵐ[volume] leading T q p ∪ trailing T q p := by
  filter_upwards [no_ties q p] with z hz
  constructor
  · intro h
    rcases has_latest hn hz with hl | hr
    · exact Or.inl ⟨h,hl⟩
    exact Or.inr ⟨h,hr⟩
  exact fun h => h.elim And.left And.left

theorem partition_integral (hn : 1 ≤ q + p) {f : Times q × Times p → ℂ}
    (hi : IntegrableOn f (simplex T q ×ˢ simplex T p)) :
    (∫ z in simplex T q ×ˢ simplex T p, f z) =
      (∫ z in leading T q p, f z) + (∫ z in trailing T q p, f z) := by
  rw [setIntegral_congr_set (leading_ae T hn)]
  exact setIntegral_union (leading_disjoint _ _ _) (trailing_measurable _ _ _)
    (hi.mono_set Set.inter_subset_left) (hi.mono_set Set.inter_subset_left)


end LastTime
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
