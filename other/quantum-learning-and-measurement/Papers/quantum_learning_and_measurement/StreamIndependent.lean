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

public import Papers.quantum_learning_and_measurement.StreamProduct

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Optimal independent records and an attained regularized design

An unrestricted single-site optimum need not be attained. Arbitrarily
close choices can be made at every site together, so the sum of the
single-site suprema is the least upper bound for all independent records.
The regularized single-site programs do have optimizers.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Stream

open Phase.Metrology (oneFisher oneValues oneValues_nonempty oneFisher_le_jOne
  testerFloor regular_optimum jOne jStar)

variable {ι : Type} [Fintype ι]

/-- Simultaneous approximation, with no assumption that the list is nonempty. -/
lemma sum_csSup_le {S : ι → Set ℝ} {b : ℝ} (hn : ∀ i, (S i).Nonempty)
    (hb : ∀ v : ι → ℝ, (∀ i, v i ∈ S i) → ∑ i, v i ≤ b) : ∑ i, sSup (S i) ≤ b := by
  by_contra! h
  let ε := ((∑ i, sSup (S i)) - b) / (Fintype.card ι + 1 : ℝ)
  have hp : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
  have he : ε * (Fintype.card ι + 1 : ℝ) = (∑ i, sSup (S i)) - b :=
    div_mul_cancel₀ _ (by positivity)
  choose v hv hv' using fun i => exists_lt_of_lt_csSup (hn i) (sub_lt_self _ hp)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hv' i).le)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  linarith only [he, hs, hb v hv, hp]

variable [DecidableEq ι] {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  [∀ i, Nonempty (n i)] {V : Spaces n} {X D U W : ∀ i, Mat (n i)}

/-- Each local outcome type has its own cardinality. -/
def independentValues (V : Spaces n) (X D : ∀ i, Mat (n i)) : Set ℝ :=
  {v | ∃ (m : ι → ℕ) (G : ∀ i, Fin (m i) → Mat (n i)),
    (∀ i y, (G i y).PosSemidef) ∧ (∀ i, tester (V i) (∑ y, G i y)) ∧
    v = fisher (independent G) X D}

theorem independent_sup (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hX : ∀ i, X i = U i * (U i)ᴴ)
    (hD : ∀ i, D i = W i * (U i)ᴴ + U i * (W i)ᴴ)
    (hr : ∀ i F, tester (V i) F → rp F (D i) = 0) :
    IsLUB (independentValues V X D) (∑ i, jOne (V i) (X i) (D i)) := by
  constructor
  · rintro _ ⟨m,G,hG,hg,rfl⟩
    rw [independent_fisher hx hX hD hG hg (fun i => hr i _ (hg i))]
    exact Finset.sum_le_sum fun i _ => oneFisher_le_jOne (hX i) (hD i) (hG i) (hg i)
  · intro b hb
    apply sum_csSup_le (fun i => oneValues_nonempty (hv i) (X i) (D i))
    intro v h
    choose m G hG hg he using h
    apply hb
    refine ⟨m,G,hG,hg,?_⟩
    rw [independent_fisher hx hX hD hG hg (fun i => hr i _ (hg i))]
    exact Finset.sum_congr rfl fun i _ => he i

theorem independent_lower (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hX : ∀ i, X i = U i * (U i)ᴴ)
    (hD : ∀ i, D i = W i * (U i)ᴴ + U i * (W i)ᴴ)
    (hr : ∀ i F, tester (V i) F → rp F (D i) = 0) :
    (∑ i, jOne (V i) (X i) (D i)) ≤ jAll V X D := by
  apply (independent_sup hv hx hX hD hr).2
  rintro _ ⟨m,G,hG,hg,rfl⟩
  exact fisher_le_jAll hv hx hX hD hr (independent_psd hG) (independent_normalized hg)

/-- A single family of finite local measurements realizes all regularized
optima simultaneously, with the same retained fraction after summing. -/
theorem regular_product (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hX : ∀ i, X i = U i * (U i)ᴴ)
    (hD : ∀ i, D i = W i * (U i)ᴴ + U i * (W i)ᴴ)
    (hr : ∀ i F, tester (V i) F → rp F (D i) = 0) :
    ∃ G : ∀ i, n i → Mat (n i), (∀ i y, (G i y).PosSemidef) ∧
      (∀ i, tester (V i) (∑ y, G i y)) ∧ (∀ i, testerFloor (n i) ≤ ∑ y, G i y) ∧
      (∀ i, oneFisher (G i) (X i) (D i) = jStar (V i) (X i) (D i)) ∧
      (∀ y, (independent G y).PosSemidef) ∧ normalized V (∑ y, independent G y) ∧
      fisher (independent G) X D = ∑ i, jStar (V i) (X i) (D i) ∧
      (499/500 : ℝ) * (∑ i, jOne (V i) (X i) (D i)) ≤ fisher (independent G) X D := by
  choose G hG hg hfloor he hc using fun i => regular_optimum (hv i) (hX i) ⟨W i,hD i⟩
  refine ⟨G,hG,hg,hfloor,he,independent_psd hG,independent_normalized hg,?_⟩
  rw [independent_fisher hx hX hD hG hg (fun i => hr i _ (hg i)), Finset.mul_sum]
  exact ⟨Finset.sum_congr rfl fun i _ => he i,Finset.sum_le_sum fun i _ => hc i⟩

variable {f : ℝ → ∀ i, Mat (n i)} {t l u : ℝ}

theorem independent_law_lower (hv : ∀ i, traceless (V i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (V i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) :
    (∑ i, jOne (V i) (f t i) (D i)) ≤ jAll V (f t) D := by
  obtain ⟨U,W,hX,hD,hr⟩ := curve_data ht hp hf
  exact independent_lower hv (hp t ht) hX hD hr

/-- The attainable design evaluated by differentiating its observed law. -/
theorem independent_design (hv : ∀ i, traceless (V i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (V i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) :
    ∃ G : ∀ i, n i → Mat (n i), (∀ i y, (G i y).PosSemidef) ∧
      (∀ i, tester (V i) (∑ y, G i y)) ∧ (∀ i, testerFloor (n i) ≤ ∑ y, G i y) ∧
      (∀ i, oneFisher (G i) (f t i) (D i) = jStar (V i) (f t i) (D i)) ∧
      (∀ y, (independent G y).PosSemidef) ∧ normalized V (∑ y, independent G y) ∧
      lawInformation (independent G) f t = ∑ i, jStar (V i) (f t i) (D i) ∧
      (499/500 : ℝ) * (∑ i, jOne (V i) (f t i) (D i)) ≤ lawInformation (independent G) f t := by
  obtain ⟨U,W,hX,hD,hr⟩ := curve_data ht hp hf
  obtain ⟨G,hG,hg,hfloor,he,hi,hn,hval,hc⟩ := regular_product hv (hp t ht) hX hD hr
  refine ⟨G,hG,hg,hfloor,he,hi,hn,?_⟩
  rw [lawInformation_eq (fun i => (hp t ht i).1) hf hi]
  exact ⟨hval,hc⟩


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
