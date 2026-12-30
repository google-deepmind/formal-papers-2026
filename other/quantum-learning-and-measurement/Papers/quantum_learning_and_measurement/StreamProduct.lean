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

public import Papers.quantum_learning_and_measurement.StreamLaw
public import Papers.quantum_learning_and_measurement.StreamMoments

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Independent local experiments on different devices

The whole Cartesian product of local outcomes is retained. The joint
probability factors and its derivative is the probability times the sum
of local scores. This holds also at singular processes.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Stream

open Phase.Metrology (oneFisher outcome_score gram_derivative_hermitian trace_real
  rp_sum score_term)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n Ω : ι → Type}
  {X D U W : ∀ i, Mat (n i)} {G : ∀ i, Ω i → Mat (n i)}

/-- One product effect for each complete record. -/
def independent (G : ∀ i, Ω i → Mat (n i)) (y : ∀ i, Ω i) : Mat (∀ i, n i) :=
  tensor (fun i => G i (y i))

theorem independent_total [∀ i, Fintype (Ω i)] (G : ∀ i, Ω i → Mat (n i)) :
    (∑ y, independent G y) = tensor (fun i => ∑ a, G i a) := by
  ext x z
  simp only [independent, Matrix.sum_apply, tensor_apply]
  exact (Fintype.prod_sum (κ := Ω) (fun i a => G i a (x i) (z i))).symm

variable [∀ i, Fintype (n i)]

lemma trace_slot_mul (Y X : ∀ i, Mat (n i)) (i : ι) (A : Mat (n i)) :
    (tensor Y * slot X i A).trace = (Y i * A).trace *
      ∏ j ∈ Finset.univ.erase i, (Y j * X j).trace := by
  rw [slot, tensor_pair, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

variable [∀ i, DecidableEq (n i)] {V : Spaces n}

omit [∀ i, DecidableEq (n i)] [∀ i, Fintype (n i)] [DecidableEq ι] in
theorem independent_psd [∀ i, Finite (n i)] (hG : ∀ i y, (G i y).PosSemidef) (y : ∀ i, Ω i) :
    (independent G y).PosSemidef := by
  classical
  let _ : ∀ i, Fintype (n i) := fun i => Fintype.ofFinite (n i)
  exact tensor_psd fun i => hG i _

omit [∀ i, DecidableEq (n i)] in
theorem independent_weight (hx : ∀ i, (X i).PosSemidef) (hG : ∀ i y, (G i y).PosSemidef)
    (y : ∀ i, Ω i) :
    rp (independent G y) (tensor X) = recordWeight (fun i a => rp (G i a) (X i)) y := by
  classical
  apply Complex.ofReal_injective
  rw [trace_re_eq (independent_psd hG _) (tensor_psd hx), independent, tensor_pair,
    recordWeight, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun i _ => (trace_re_eq (hG i _) (hx i)).symm

omit [∀ i, DecidableEq (n i)] in
theorem independent_derivative (hX : ∀ i, X i = U i * (U i)ᴴ)
    (hD : ∀ i, D i = W i * (U i)ᴴ + U i * (W i)ᴴ)
    (hG : ∀ i y, (G i y).PosSemidef) (y : ∀ i, Ω i) :
    rp (independent G y) (tangent X D) = recordWeight (fun i a => rp (G i a) (X i)) y *
      recordScore (fun i a => rp (G i a) (D i) / rp (G i a) (X i)) y := by
  have hx : ∀ i, (X i).PosSemidef := fun i =>
    (hX i).symm ▸ posSemidef_self_mul_conjTranspose (U i)
  have hd : ∀ i, (D i).IsHermitian := fun i =>
    (hD i).symm ▸ gram_derivative_hermitian (U i) (W i)
  rw [tangent, rp_sum, recordScore, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (∏ j ∈ Finset.univ.erase i, (G j (y j) * X j).trace) =
      ((∏ j ∈ Finset.univ.erase i, rp (G j (y j)) (X j) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun j _ => (trace_re_eq (hG j _) (hx j)).symm
  rw [rp, independent, trace_slot_mul, he, ← trace_real (hG i _).isHermitian (hd i),
    ← Complex.ofReal_mul, Complex.ofReal_re, recordWeight,
    ← Finset.mul_prod_erase Finset.univ (fun j => rp (G j (y j)) (X j)) (Finset.mem_univ i),
    mul_right_comm, outcome_score (hX i) (hD i) (hG i _)]

variable [∀ i, Fintype (Ω i)]

theorem independent_normalized (ht : ∀ i, tester (V i) (∑ y, G i y)) :
    normalized V (∑ y, independent G y) := by
  rw [independent_total]
  exact testers_normalized ht

/-- Different local testers give exactly additive Fisher information if their
respective total weights have zero derivatives. -/
theorem independent_fisher (hx : ∀ i, proc (V i) (X i))
    (hX : ∀ i, X i = U i * (U i)ᴴ)
    (hD : ∀ i, D i = W i * (U i)ᴴ + U i * (W i)ᴴ)
    (hG : ∀ i y, (G i y).PosSemidef) (ht : ∀ i, tester (V i) (∑ y, G i y))
    (hz : ∀ i, rp (∑ y, G i y) (D i) = 0) :
    fisher (independent G) X D = ∑ i, oneFisher (G i) (X i) (D i) := by
  let p := fun i a => rp (G i a) (X i)
  let s := fun i a => rp (G i a) (D i) / rp (G i a) (X i)
  have hp (i : ι) : ∑ a, p i a = 1 := by
    rw [← (ht i).rp_eq (hx i), rp_sum]
    exact Finset.sum_congr rfl fun _ _ => rp_comm _ _
  have hs (i : ι) (a : Ω i) : p i a * s i a = rp (G i a) (D i) :=
    outcome_score (hX i) (hD i) (hG i a)
  have hm (i : ι) : ∑ a, p i a * s i a = 0 := by
    rw [← hz i, rp_comm, rp_sum]
    exact Finset.sum_congr rfl fun a _ => (hs i a).trans (rp_comm _ _)
  have hv (i : ι) : ∑ a, p i a * s i a ^ 2 = oneFisher (G i) (X i) (D i) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← score_term, hs]
  rw [fisher]
  simp only [independent_derivative hX hD hG, independent_weight (fun i => (hx i).1) hG]
  exact (record_information p s hp hm).trans (Finset.sum_congr rfl fun i _ => hv i)

variable {f : ℝ → ∀ i, Mat (n i)} {t l u : ℝ}

omit [∀ i, Fintype (Ω i)] in
omit [∀ i, DecidableEq (n i)] in
/-- The complete record law factors at every parameter in the process domain. -/
theorem independent_law (hx : ∀ i, (f t i).PosSemidef) (hG : ∀ i y, (G i y).PosSemidef)
    (y : ∀ i, Ω i) :
    outcomeLaw (independent G) f y t = ∏ i, rp (G i (y i)) (f t i) := by
  classical
  exact independent_weight hx hG y

/-- Exact additivity for ordinary derivatives of observed probabilities. -/
theorem independent_lawInformation (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (V i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t)
    (hG : ∀ i y, (G i y).PosSemidef) (hg : ∀ i, tester (V i) (∑ y, G i y)) :
    lawInformation (independent G) f t = ∑ i, oneFisher (G i) (f t i) (D i) := by
  obtain ⟨U,W,hX,hD,hr⟩ := curve_data ht hp hf
  rw [lawInformation_eq (fun i => (hp t ht i).1) hf (independent_psd hG)]
  exact independent_fisher (hp t ht) hX hD hG hg (fun i => hr i _ (hg i))


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
