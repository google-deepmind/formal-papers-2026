/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.PPTransferGadget
public import Papers.arxiv_2609_32357.PPTransferSampling
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transferring stability bounds by equality-free pp definitions

The reduction of Lemma 4.10 samples distinct spare blocks, expands each constraint, then
independently deletes replacement occurrences. This file works with the two finite mixtures
of output laws and preserves the quantifier order of the lower-bound hypothesis.
-/

namespace Papers.arxiv_2609_32357

public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace ReplacementSystem

variable {Λ Γ : Language} {a b K : ℕ} {V ι : Type} [Fintype V] [DecidableEq V]

local instance {X : Type} [Finite X] : Finite (HammingAssignment X) :=
  Finite.of_equiv (X → Bool) Hamming.toHamming

private def projectedLaw (A : Algorithm)
    (S : Multiset (Fin K × Constraint (Augmented V K b))) : OutputLaw V :=
  (A (S.map Prod.snd)).restrict originalEmbedding

private theorem integral_projectedLaw (A : Algorithm)
    (S : Multiset (Fin K × Constraint (Augmented V K b))) (f : HammingAssignment V → ℝ) :
    (∫ y, f y ∂(projectedLaw A S).measure) =
      ∫ x, f (Hamming.toHamming (Hamming.ofHamming x ∘ originalEmbedding)) ∂
        (A (S.map Prod.snd)).measure := by
  rw [projectedLaw, OutputLaw.measure_restrict]
  exact integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable

private theorem projectedLaw_dist_le (A : Algorithm)
    (S T : Multiset (Fin K × Constraint (Augmented V K b))) :
    wasserstein (projectedLaw A S) (projectedLaw A T) ≤
      wasserstein (A (S.map Prod.snd)) (A (T.map Prod.snd)) :=
  wasserstein_restrict_le _ _ _

/-- Law of the reduced algorithm with an indexed source instance and specified spare capacity. -/
def transferLaw [Fintype ι] (g : ReplacementSystem Λ Γ a b) (A : Algorithm)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (c : ι → Constraint V) (slot : ι ↪ Fin K) :
    OutputLaw V := uniformLaw fun π : Equiv.Perm (Fin K) =>
      retainedLaw (g.expansion c (slot.trans π.toEmbedding)) p hp hp' (projectedLaw A)

theorem transferLaw_slot_eq [Fintype ι] (g : ReplacementSystem Λ Γ a b) (A : Algorithm)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (c : ι → Constraint V) (s t : ι ↪ Fin K) :
    g.transferLaw A p hp hp' c s = g.transferLaw A p hp hp' c t :=
  uniformLaw_perm_embedding K s t (fun f =>
    retainedLaw (g.expansion c f) p hp hp' (projectedLaw A))

theorem transferLaw_reindex {J : Type} [Fintype J] [Fintype ι]
    (g : ReplacementSystem Λ Γ a b) (A : Algorithm) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (c : J → Constraint V) (slot : J ↪ Fin K) (e : ι ≃ J) :
    g.transferLaw A p hp hp' (c ∘ e) (e.toEmbedding.trans slot) =
      g.transferLaw A p hp hp' c slot := by
  unfold transferLaw
  apply congrArg uniformLaw
  funext π
  rw [Function.Embedding.trans_assoc, g.expansion_reindex]

/-- An indexed presentation only affects the auxiliary randomness, not the output law. -/
theorem transferLaw_eq_of_indexedMultiset_eq {J : Type} [Fintype J] [Fintype ι]
    (g : ReplacementSystem Λ Γ a b) (A : Algorithm) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (c : ι → Constraint V) (d : J → Constraint V) (s : ι ↪ Fin K) (t : J ↪ Fin K)
    (h : indexedMultiset c = indexedMultiset d) :
    g.transferLaw A p hp hp' c s = g.transferLaw A p hp hp' d t := by
  obtain ⟨e, he⟩ := exists_indexEquiv_of_indexedMultiset_eq c d h
  rw [g.transferLaw_slot_eq A p hp hp' c s (e.toEmbedding.trans t)]
  have hc : d ∘ e = c := funext he
  rw [← hc, g.transferLaw_reindex]

/-- The reduction reserves `max (D |V|) |C|` spare blocks. -/
def transferAlgorithm (g : ReplacementSystem Λ Γ a b) (D : ℕ) (A : Algorithm)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : Algorithm :=
  fun {V} _ _ I => g.transferLaw A p hp hp' (exists_indexedMultiset I).choose
    (Fin.castLEEmb (le_max_right (D * Fintype.card V) I.card))

theorem transferAlgorithm_eq_transferLaw [Fintype ι] (g : ReplacementSystem Λ Γ a b)
    (D : ℕ) (A : Algorithm) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (I : Instance V)
    (c : ι → Constraint V) (slot : ι ↪ Fin K) (hc : indexedMultiset c = I)
    (hK : max (D * Fintype.card V) I.card = K) :
    g.transferAlgorithm D A p hp hp' I = g.transferLaw A p hp hp' c slot := by
  subst K
  exact g.transferLaw_eq_of_indexedMultiset_eq A p hp hp' _ _ _ _
    ((exists_indexedMultiset I).choose_spec.trans hc.symm)

omit [Fintype V] [DecidableEq V] in
private theorem sample_valid [Fintype ι] (g : ReplacementSystem Λ Γ a b)
    (c : ι → Constraint V) (slot : ι ↪ Fin K) (hc : ∀ i, (c i).relation ∈ Λ)
    (hSat : Instance.Satisfiable (indexedMultiset c))
    {S : Multiset (Fin K × Constraint (Augmented V K b))} (hS : S ≤ g.expansion c slot) :
    Instance.Over (S.map Prod.snd) Γ ∧ Instance.Satisfiable (S.map Prod.snd) := by
  have hm := Multiset.map_le_map (f := Prod.snd) hS
  exact ⟨Instance.over_of_le hm (g.expansion_over c slot),
    Instance.satisfiable_of_le hm (g.expansion_satisfiable c slot hc hSat)⟩

private theorem projectedLaw_violations_le [Fintype ι] (g : ReplacementSystem Λ Γ a b)
    (A : Algorithm) {η : ℝ} (hη : 0 ≤ η) (hA : Approximates A Γ η)
    (c : ι → Constraint V) (slot : ι ↪ Fin K) (hc : ∀ i, (c i).relation ∈ Λ)
    (hSat : Instance.Satisfiable (indexedMultiset c))
    {S : Multiset (Fin K × Constraint (Augmented V K b))} (hS : S ≤ g.expansion c slot) :
    expectedViolations (indexedMultiset c) (projectedLaw A S) ≤
      (g.expansion c slot).card - (S.card : ℝ) + η * (g.expansion c slot).card := by
  let E := g.expansion c slot
  let I := S.map Prod.snd
  let μ := A I
  obtain ⟨hOver, hISat⟩ := g.sample_valid c slot hc hSat hS
  have hcard : S.card ≤ E.card := Multiset.card_le_card hS
  have hpoint (x : Augmented V K b → Bool) :
      (Instance.violations (indexedMultiset c) (x ∘ originalEmbedding) : ℝ) ≤
        (E.card : ℝ) - S.card + (Instance.violations I x : ℝ) := by
    rw [← Nat.cast_sub hcard]
    exact_mod_cast g.source_violations_le_missing_add_violations c slot hc x hS
  unfold expectedViolations
  rw [integral_projectedLaw]
  simp only [Hamming.ofHamming_toHamming]
  calc
    _ ≤ ∫ x, (E.card : ℝ) - S.card +
        (Instance.violations I (Hamming.ofHamming x) : ℝ) ∂μ.measure :=
      integral_mono (μ.integrable _) (μ.integrable _) fun x => hpoint (Hamming.ofHamming x)
    _ = (E.card : ℝ) - S.card + expectedViolations I μ := by
      rw [integral_add (μ.integrable _) (μ.integrable _), expectedViolations]
      simp
    _ ≤ (E.card : ℝ) - S.card + η * I.card := add_le_add le_rfl (hA I hOver hISat)
    _ ≤ (E.card : ℝ) - S.card + η * E.card := by
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hη)
      exact_mod_cast (show I.card ≤ E.card by simpa only [I, Multiset.card_map] using hcard)

/-- Expected violations increase by at most the expected number of missing atoms, in addition to
the approximation error of the target algorithm. -/
theorem transferAlgorithm_approximates (g : ReplacementSystem Λ Γ a b) (D : ℕ) (A : Algorithm)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hA : Approximates A Γ (1 - p)) :
    Approximates (g.transferAlgorithm D A p hp hp') Λ (2 * a * (1 - p)) := by
  intro W _ _ I hOver hSat
  change expectedViolations I (g.transferAlgorithm D A p hp hp' I) ≤ _
  obtain ⟨c, hI⟩ := exists_indexedMultiset I
  let slot := Fin.castLEEmb (le_max_right (D * Fintype.card W) I.card)
  rw [g.transferAlgorithm_eq_transferLaw D A p hp hp' I c slot hI rfl]
  have hI' := congrArg (fun J => expectedViolations J (g.transferLaw A p hp hp' c slot)) hI.symm
  rw [hI']
  have hc (i : Fin I.card) : (c i).relation ∈ Λ :=
    hOver _ (hI ▸ (mem_indexedMultiset c (c i)).mpr ⟨i, rfl⟩)
  unfold transferLaw expectedViolations
  rw [integral_uniformLaw]
  have hη := sub_nonneg.mpr hp'
  calc
    _ ≤ uniformExpectation (fun _ : Equiv.Perm (Fin (max (D * Fintype.card W) I.card)) =>
        2 * (a : ℝ) * (1 - p) * (indexedMultiset c).card) := by
      apply uniformExpectation_mono
      intro π
      let s := slot.trans π.toEmbedding
      let E := g.expansion c s
      rw [integral_retainedLaw]
      have hBound : (E.card : ℝ) ≤ (a : ℝ) * (indexedMultiset c).card := by
        rw [indexedMultiset_card]
        exact_mod_cast g.expansion_card_le c s
      calc
        _ ≤ retentionExpectation E (fun S => (E.card : ℝ) - S.card + (1 - p) * E.card) p :=
          retentionExpectation_mono hp hp' (fun _ hS =>
            g.projectedLaw_violations_le A hη hA c s hc (hI.symm ▸ hSat) hS)
        _ = 2 * (1 - p) * E.card := by
          rw [retentionExpectation_add_fun, retentionExpectation_missing,
            retentionExpectation_const]
          ring
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left hBound (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hη)
          linarith only [h]
    _ = _ := by rw [uniformExpectation_const, hI]

private theorem projectedDeletionSum_le (A : Algorithm)
    (S : Multiset (Fin K × Constraint (Augmented V K b))) :
    (S.map fun e => wasserstein (projectedLaw A S) (projectedLaw A (S.erase e))).sum ≤
      (S.card : ℝ) * averageSensitivity A (S.map Prod.snd) := by
  classical
  let I := S.map Prod.snd
  have hcost : (S.map fun e => wasserstein (projectedLaw A S) (projectedLaw A (S.erase e))).sum ≤
      (I.map fun e => wasserstein (A I) (A (I.erase e))).sum := by
    simp only [I, Multiset.map_map, Function.comp_def]
    apply Multiset.sum_map_le_sum_map
    intro e he
    simpa only [Multiset.map_erase_of_mem Prod.snd S he] using projectedLaw_dist_le A S (S.erase e)
  change _ ≤ (S.card : ℝ) * averageSensitivity A I
  by_cases hI : I = 0
  · simpa only [hI, Multiset.map_zero, Multiset.sum_zero, averageSensitivity_empty, mul_zero]
      using hcost
  · have hS : (S.card : ℝ) ≠ 0 := by
      exact_mod_cast (show S.card ≠ 0 from (by simpa [I] using (Multiset.card_pos.mpr hI).ne'))
    simpa only [averageSensitivity_eq_div A I hI, show I.card = S.card by simp [I],
      mul_div_cancel₀ _ hS] using hcost

/-- The expected average sensitivity of the sampled target instance. -/
@[expose] def sampledAverageSensitivity [Fintype ι] (g : ReplacementSystem Λ Γ a b) (A : Algorithm)
    (p : ℝ) (c : ι → Constraint V) (slot : ι ↪ Fin K) : ℝ :=
  uniformExpectation fun π : Equiv.Perm (Fin K) =>
    retentionExpectation (g.expansion c (slot.trans π.toEmbedding))
      (fun S => averageSensitivity A (S.map Prod.snd)) p

/-- The average-sensitive cost of one source deletion is bounded by averaging the costs of
the tagged replacement deletions. Both input sizes use the same spare capacity. -/
theorem transferAlgorithm_averageSensitivity_le [Fintype ι]
    (g : ReplacementSystem Λ Γ a b) (D : ℕ) (A : Algorithm) (p : ℝ)
    (hp : 0 ≤ p) (hp' : p < 1) (I : Instance V) (hI₀ : I ≠ 0)
    (hSparse : I.card ≤ D * Fintype.card V) (c : ι → Constraint V) (hc : indexedMultiset c = I)
    (slot : ι ↪ Fin (D * Fintype.card V)) :
    averageSensitivity (g.transferAlgorithm D A p hp hp'.le) I ≤
      a * ((1 - p)⁻¹) ^ (a - 1) * g.sampledAverageSensitivity A p c slot := by
  classical
  let B : Algorithm := g.transferAlgorithm D A p hp hp'.le
  let K := D * Fintype.card V
  let P := Equiv.Perm (Fin K)
  let μ : Multiset (Fin K × Constraint (Augmented V K b)) → OutputLaw V := projectedLaw A
  let s (π : P) := slot.trans π.toEmbedding
  let E (π : P) := g.expansion c (s π)
  let G (π : P) (i : ι) := g.occurrenceBlock c (s π) i
  let F := ((1 - p)⁻¹) ^ (a - 1)
  let q (π : P) (i : ι) := ((G π i).map (retentionDeletionCost (E π) μ p)).sum
  have hη : 0 < 1 - p := sub_pos.mpr hp'
  have hF : 0 ≤ F := pow_nonneg (inv_nonneg.mpr hη.le) _
  have h_inv : 1 ≤ (1 - p)⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ hη, one_mul]; linarith
  have hW (i : ι) : wasserstein (B I) (B (I.erase (c i))) ≤
      uniformExpectation (fun π => F * q π i) := by
    let d (j : {j // j ≠ i}) := c j.val
    let t := remainingSlots slot i
    have hd : indexedMultiset d = I.erase (c i) := by
      rw [indexedMultiset_delete, hc]
    have hK' : max (D * Fintype.card V) (I.erase (c i)).card = K :=
      max_eq_left ((Multiset.card_erase_le (s := I) (a := c i)).trans hSparse)
    change wasserstein (g.transferAlgorithm D A p hp hp'.le I)
      (g.transferAlgorithm D A p hp hp'.le (I.erase (c i))) ≤ _
    rw [g.transferAlgorithm_eq_transferLaw D A p hp hp'.le I c slot hc (max_eq_left hSparse),
      g.transferAlgorithm_eq_transferLaw D A p hp hp'.le _ d t hd hK']
    unfold transferLaw
    apply (wasserstein_uniformLaw_le _ _).trans
    apply uniformExpectation_mono
    intro π
    let R := g.expansion d (t.trans π.toEmbedding)
    have hE : E π = G π i + R := g.expansion_eq_add_remaining c (s π) i
    have hbound := wasserstein_retainedLaw_removeBlock (G π i) R μ hp hp'
    rw [← hE] at hbound
    have hGcard : (G π i).card ≤ a := g.occurrenceBlock_card_le c (s π) i
    have hsum : 0 ≤ q π i := by
      apply Multiset.sum_nonneg
      intro r hr
      obtain ⟨e, _, rfl⟩ := Multiset.mem_map.mp hr
      exact retentionDeletionCost_nonneg _ _ hp hp'.le _
    exact hbound.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ h_inv (Nat.sub_le_sub_right hGcard 1)) hsum)
  have hq (π : P) : (∑ i, q π i) = ((E π).map (retentionDeletionCost (E π) μ p)).sum := by
    have he : E π = ∑ i, G π i := g.expansion_eq_sum_blocks c (s π)
    simpa only [AddMonoidHom.comp_apply, Multiset.coe_sumAddMonoidHom,
      Multiset.coe_mapAddMonoidHom, ← he] using
      (map_sum (Multiset.sumAddMonoidHom.comp
        (Multiset.mapAddMonoidHom (retentionDeletionCost (E π) μ p))) (G π) Finset.univ).symm
  have hM (π : P) : (∑ i, q π i) ≤ (a : ℝ) * I.card *
      retentionExpectation (E π) (fun S => averageSensitivity A (S.map Prod.snd)) p := by
    rw [hq, sum_retentionDeletionCost_eq, ← retentionExpectation_mul_const]
    apply retentionExpectation_mono hp hp'.le
    intro S hS
    have hcard : S.card ≤ a * I.card := (Multiset.card_le_card hS).trans (by
      rw [← hc, indexedMultiset_card]
      exact g.expansion_card_le c (s π))
    exact (projectedDeletionSum_le A S).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hcard) (averageSensitivity_nonneg _ _))
  rw [averageSensitivity_eq_div B I hI₀]
  have hcard_pos : (0 : ℝ) < I.card := Nat.cast_pos.mpr (Multiset.card_pos.mpr hI₀)
  apply (div_le_iff₀ hcard_pos).mpr
  let f (e : Constraint V) := wasserstein (B I) (B (I.erase e))
  have hshow : (I.map f).sum = ∑ i, f (c i) := by
    calc
      _ = ((indexedMultiset c).map f).sum := congrArg (fun S : Instance V => (S.map f).sum) hc.symm
      _ = _ := by rw [indexedMultiset, Multiset.map_map]; rfl
  change (I.map f).sum ≤ _
  rw [hshow]
  calc
    _ ≤ ∑ i, uniformExpectation (fun π => F * q π i) := Finset.sum_le_sum fun i _ => hW i
    _ = uniformExpectation (fun π => F * ∑ i, q π i) := by
      rw [sum_uniformExpectation]
      simp only [Finset.mul_sum]
    _ ≤ uniformExpectation (fun π => F * ((a : ℝ) * I.card * retentionExpectation (E π)
        (fun S => averageSensitivity A (S.map Prod.snd)) p)) :=
      uniformExpectation_mono (fun π => mul_le_mul_of_nonneg_left (hM π) hF)
    _ = _ := by
      simp only [← mul_assoc, uniformExpectation_mul_const, sampledAverageSensitivity, F, E, s]
      ring

end ReplacementSystem

end

end

end Papers.arxiv_2609_32357
