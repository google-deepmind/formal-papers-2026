/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.LawTransfer
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Occurrences and uniform spare-block assignments

A finite index type distinguishes repeated constraints. The multiset determines every fiber
cardinality. Uniform spare-block choices can be realized by extending an arbitrary initial
injection to a random permutation of the spare labels.
-/

namespace Papers.arxiv_2609_32357

public section

noncomputable section

open MeasureTheory TauCeti
open scoped BigOperators ENNReal

/-- The multiset enumerated once by an indexed family, preserving duplicate values. -/
@[expose] def indexedMultiset {ι C : Type} [Fintype ι] (f : ι → C) : Multiset C :=
  Finset.univ.val.map f

@[simp]
theorem indexedMultiset_card {ι C : Type} [Fintype ι] (f : ι → C) :
    (indexedMultiset f).card = Fintype.card ι := by simp [indexedMultiset]

@[simp]
theorem mem_indexedMultiset {ι C : Type} [Fintype ι] (f : ι → C) (c : C) :
    c ∈ indexedMultiset f ↔ ∃ i, f i = c := by
  simp [indexedMultiset, Multiset.mem_map]

theorem indexedMultiset_sum {ι M : Type} [Fintype ι] [AddCommMonoid M] (f : ι → M) :
    (indexedMultiset f).sum = ∑ i, f i := rfl

theorem indexedMultiset_reindex {ι ι' C : Type} [Fintype ι] [Fintype ι'] (f : ι' → C)
    (e : ι ≃ ι') : indexedMultiset (f ∘ e) = indexedMultiset f := by
  unfold indexedMultiset
  rw [← Multiset.map_map]
  congr 1
  exact congrArg Finset.val (Finset.map_univ_equiv e)

/-- Relabeling a finite enumeration of a multiset can preserve every constraint value. -/
theorem exists_indexEquiv_of_indexedMultiset_eq {ι ι' C : Type} [Fintype ι] [Fintype ι']
    (f : ι → C) (g : ι' → C) (h : indexedMultiset f = indexedMultiset g) :
    ∃ e : ι ≃ ι', ∀ i, g (e i) = f i := by
  classical
  have hc {J : Type} [Fintype J] (F : J → C) (v : C) :
      Fintype.card {j // F j = v} = (indexedMultiset F).count v := by
    simp only [Fintype.card_subtype, indexedMultiset, Multiset.count_eq_card_filter_eq,
      Multiset.filter_map, Multiset.card_map, Finset.card, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr (fun i _ => eq_comm)
  let e : ∀ v : C, {i // f i = v} ≃ {i // g i = v} :=
    fun v => Fintype.equivOfCardEq (by rw [hc, hc, h])
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

/-- Represent a multiset by its list indices. Subsequent laws are invariant under reindexing. -/
theorem exists_indexedMultiset {C : Type} (S : Multiset C) :
    ∃ f : Fin S.card → C, indexedMultiset f = S := by
  let f (i : Fin S.card) := S.toList.get (Fin.cast (by simp) i)
  refine ⟨f, ?_⟩
  let e : Fin S.toList.length ≃ Fin S.card := finCongr (by simp)
  rw [← indexedMultiset_reindex f e]
  change indexedMultiset S.toList.get = S
  rw [indexedMultiset, Finset.val_univ_fin, Multiset.map_coe, ← List.ofFn_eq_map,
    List.ofFn_get, Multiset.coe_toList]

/-- Removing one index erases only the corresponding multiset occurrence. -/
theorem indexedMultiset_delete {ι C : Type} [Fintype ι] [DecidableEq ι] [DecidableEq C]
    (f : ι → C) (i : ι) : indexedMultiset (fun j : {j // j ≠ i} => f j.val) =
      (indexedMultiset f).erase (f i) := by
  classical
  let e : {j // j ≠ i} ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  have he : (Finset.univ : Finset {j // j ≠ i}).map e = Finset.univ.erase i := by
    ext j
    constructor
    · intro hj
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_erase.mpr ⟨k.property, Finset.mem_univ _⟩
    · intro hj
      have hne := (Finset.mem_erase.mp hj).1
      exact Finset.mem_map.mpr ⟨⟨j, hne⟩, Finset.mem_univ _, rfl⟩
  have hi : (Finset.univ : Finset ι).val = i ::ₘ (Finset.univ.erase i).val := by
    rw [Finset.erase_val, Multiset.cons_erase (by simp)]
  unfold indexedMultiset
  rw [hi, Multiset.map_cons, Multiset.erase_cons_head, ← he, Finset.map_val, Multiset.map_map]
  rfl

private def uniformWeight (ι : Type) [Fintype ι] : ι → ℝ≥0∞ :=
  fun _ => (Fintype.card ι : ℝ≥0∞)⁻¹

private theorem uniformWeight_sum (ι : Type) [Fintype ι] [Nonempty ι] :
    (∑ i : ι, uniformWeight ι i) = 1 := by
  simp only [uniformWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by simp [Fintype.card_ne_zero]) (ENNReal.natCast_ne_top _)

/-- Uniform averaging over a finite type, with the empty sum equal to zero. -/
def uniformExpectation {ι : Type} [Fintype ι] (f : ι → ℝ) : ℝ :=
  ∑ i, (uniformWeight ι i).toReal * f i

theorem uniformExpectation_eq_div_card {ι : Type} [Fintype ι] (f : ι → ℝ) :
    uniformExpectation f = (∑ i, f i) / Fintype.card ι := by
  simp [uniformExpectation, uniformWeight, ENNReal.toReal_inv, div_eq_mul_inv,
    Finset.sum_mul, mul_comm]

/-- The uniform mixture of laws indexed by finite spare-label permutations. -/
def uniformLaw {ι V : Type} [Fintype ι] [Nonempty ι] [Fintype V]
    (μ : ι → OutputLaw V) : OutputLaw V :=
  OutputLaw.mixture (uniformWeight ι) (uniformWeight_sum ι) μ

theorem uniformLaw_reindex {ι ι' V : Type} [Fintype ι] [Fintype ι'] [Nonempty ι]
    [Nonempty ι'] [Fintype V] (μ : ι' → OutputLaw V) (e : ι ≃ ι') :
    uniformLaw (μ ∘ e) = uniformLaw μ := by
  apply WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  change (uniformLaw (μ ∘ e)).measure = (uniformLaw μ).measure
  simp only [uniformLaw, OutputLaw.measure_mixture]
  apply Fintype.sum_equiv e
  intro i
  simp [uniformWeight, Fintype.card_congr e]

theorem integral_uniformLaw {ι V : Type} [Fintype ι] [Nonempty ι] [Fintype V]
    (μ : ι → OutputLaw V) (f : HammingAssignment V → ℝ) :
    (∫ x, f x ∂(uniformLaw μ).measure) =
      uniformExpectation (fun i => ∫ x, f x ∂(μ i).measure) :=
  OutputLaw.integral_mixture _ _ _ _

theorem wasserstein_uniformLaw_le {ι V : Type} [Fintype ι] [Nonempty ι] [Fintype V]
    (μ ν : ι → OutputLaw V) :
    wasserstein (uniformLaw μ) (uniformLaw ν) ≤
      uniformExpectation (fun i => wasserstein (μ i) (ν i)) :=
  wasserstein_mixture_le _ _ _ _

theorem uniformExpectation_mono {ι : Type} [Fintype ι]
    {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : uniformExpectation f ≤ uniformExpectation g :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) ENNReal.toReal_nonneg)

@[simp]
theorem uniformExpectation_const {ι : Type} [Fintype ι] [Nonempty ι] (r : ℝ) :
    uniformExpectation (fun _ : ι => r) = r := by
  have h : (∑ i, (uniformWeight ι i).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun i : ι => fun _ =>
      (show uniformWeight ι i ≠ ∞ by simp [uniformWeight, Fintype.card_ne_zero])),
      uniformWeight_sum]
    simp
  rw [uniformExpectation, ← Finset.sum_mul, h, one_mul]

theorem uniformExpectation_mul_const {ι : Type} [Fintype ι]
    (f : ι → ℝ) (r : ℝ) :
    uniformExpectation (fun i => r * f i) = r * uniformExpectation f := by
  simp only [uniformExpectation, Finset.mul_sum, mul_left_comm _ r]

theorem sum_uniformExpectation {ι J : Type} [Fintype ι] [Fintype J]
    (f : J → ι → ℝ) :
    (∑ j, uniformExpectation (f j)) = uniformExpectation (fun i => ∑ j, f j i) := by
  simp only [uniformExpectation, Finset.mul_sum]
  exact Finset.sum_comm

/-- Changing the initial injection does not change a law after a uniform permutation of the
spare labels. This allows one execution to use the restriction of the other injection. -/
theorem uniformLaw_perm_embedding {ι W : Type} [Finite ι] [Fintype W] (K : ℕ)
    (f g : ι ↪ Fin K) (M : (ι ↪ Fin K) → OutputLaw W) :
    uniformLaw (fun π : Equiv.Perm (Fin K) => M (f.trans π.toEmbedding)) =
      uniformLaw (fun π : Equiv.Perm (Fin K) => M (g.trans π.toEmbedding)) := by
  obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair f g f.injective g.injective
  let e : Equiv.Perm (Fin K) ≃ Equiv.Perm (Fin K) := Equiv.mulRight ρ
  have h (π : Equiv.Perm (Fin K)) : f.trans (e π).toEmbedding = g.trans π.toEmbedding := by
    apply Function.Embedding.ext
    intro i
    simp [e, Equiv.Perm.mul_apply, hρ]
  calc
    _ = uniformLaw ((fun π : Equiv.Perm (Fin K) => M (f.trans π.toEmbedding)) ∘ e) :=
      (uniformLaw_reindex _ e).symm
    _ = _ := congrArg uniformLaw (funext fun π => congrArg M (h π))

end

end

end Papers.arxiv_2609_32357
