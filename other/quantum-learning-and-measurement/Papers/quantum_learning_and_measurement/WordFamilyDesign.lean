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

public import Papers.quantum_learning_and_measurement.WordFamilyValues
public import Papers.quantum_learning_and_measurement.StreamIndependent
public import Papers.quantum_learning_and_measurement.StreamFisherParity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two attainable experiments on a fixed word

The comparison uses the known design scores at the operating point.
The observed law is always differentiated with that choice fixed.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordFamily

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [DecidableEq ι]
    [∀ i, DecidableEq (n i)] {I : Finset ι} {slots : Ω → Finset ι}
    {S : Stream.Spaces n} {D : ∀ i, Mat (n i)}
    {f : ℝ → ∀ i, Mat (n i)} {t l u : ℝ}

/-- The local independent receivers and the two-outcome phase experiment
are both chosen before the parameter varies. -/
structure Design (I : Finset ι) (S : Stream.Spaces n) (f : ℝ → ∀ i, Mat (n i))
    (D : ∀ i, Mat (n i)) (t : ℝ) where
  /-- `Design.G` has type `∀ i : I, n i → Mat (n i)`. -/
  G : ∀ i : I, n i → Mat (n i)
  /-- `Design.F` has type `∀ i : I, Mat (n i)`. -/
  F : ∀ i : I, Mat (n i)
  /-- `Design.Z` has type `∀ i : I, Mat (n i)`. -/
  Z : ∀ i : I, Mat (n i)
  /-- `Design.P` has type `Mat (Row n I)`. -/
  P : Mat (Row n I)
  /-- `Design.Q` has type `Mat (Row n I)`. -/
  Q : Mat (Row n I)
  /-- `Design.local_pos` has type `∀ i y, (G i y).PosSemidef`. -/
  local_pos : ∀ i y, (G i y).PosSemidef
  /-- `Design.local_total` has type `∀ i : I, tester (S i) (∑ y, G i y)`. -/
  local_total : ∀ i : I, tester (S i) (∑ y, G i y)
  /-- `Design.floor` has type `∀ i : I, testerFloor (n i) ≤ ∑ y, G i y`. -/
  floor : ∀ i : I, testerFloor (n i) ≤ ∑ y, G i y
  /-- `Design.site` has type `∀ i, oneFisher (G i) (f t i) (D i) = jStar (S i) (f t i) (D i)`.
  -/
  site : ∀ i, oneFisher (G i) (f t i) (D i) = jStar (S i) (f t i) (D i)
  /-- `Design.product_pos` has type `∀ y, (Stream.independent G y).PosSemidef`. -/
  product_pos : ∀ y, (Stream.independent G y).PosSemidef
  /-- `Design.product_total` has type `Stream.normalized (onWord I S) (∑ y, Stream.independent G
  y)`. -/
  product_total : Stream.normalized (onWord I S) (∑ y, Stream.independent G y)
  /-- `Design.product_info` in two attainable experiments on a fixed word. -/
  product_info : Stream.lawInformation (Stream.independent G) (fun x => onWord I (f x)) t =
    ∑ i ∈ I, jStar (S i) (f t i) (D i)
  /-- `Design.parity` has type `Stream.Parity (onWord I S) (onWord I (f t)) (onWord I D) F Z P
  Q`. -/
  parity : Stream.Parity (onWord I S) (onWord I (f t)) (onWord I D) F Z P Q
  /-- `Design.optimal` in two attainable experiments on a fixed word. -/
  optimal : Stream.phaseScore (onWord I (f t)) (onWord I D) Z =
    Stream.rSigma (onWord I S) (onWord I (f t)) (onWord I D)
  /-- `Design.parity_info` has type `Stream.rSigma (onWord I S) (onWord I (f t)) (onWord I D) ^
  2 ≤`. -/
  parity_info : Stream.rSigma (onWord I S) (onWord I (f t)) (onWord I D) ^ 2 ≤
    Stream.lawInformation (Stream.bitEffects P Q) (fun x => onWord I (f x)) t

/-- Choose the independent design on ties. -/
def Design.earned (d : Design I S f D t) : ℝ :=
  if Stream.rSigma (onWord I S) (onWord I (f t)) (onWord I D) ^ 2 ≤
      ∑ i ∈ I, jStar (S i) (f t i) (D i)
    then Stream.lawInformation (Stream.independent d.G) (fun x => onWord I (f x)) t
    else Stream.lawInformation (Stream.bitEffects d.P d.Q) (fun x => onWord I (f x)) t

theorem Design.score_le (d : Design I S f D t) : score S (f t) D I ≤ d.earned := by
  unfold score earned
  split
  next h => rw [max_eq_left h, d.product_info]
  next h => rw [max_eq_right (le_of_not_ge h)]; exact d.parity_info

theorem Design.mem [Fintype Ω] (slots : Ω → Finset ι) (w : Ω)
    (d : Design (slots w) S f D t) : d.earned ∈ values slots S f t := by
  unfold earned
  split
  · exact single_mem slots w f t d.product_pos d.product_total
  · exact single_mem slots w f t d.parity.test.bit_test.1 d.parity.test.bit_test.2

variable [∀ i, Nonempty (n i)]

theorem design (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) (I : Finset ι) :
    Nonempty (Design I S f D t) := by
  let g := fun x => onWord I (f x)
  have hv' : ∀ i, traceless (onWord I S i) := fun i => hv i
  have hp' (x : ℝ) (h : x ∈ Set.Ioo l u) : ∀ i, proc (onWord I S i) (g x i) :=
    fun i => hp x h i
  have hf' : ∀ i, HasDerivAt (fun x => g x i) (onWord I D i) t := fun i => hf i
  obtain ⟨G,hg,hn,hfloor,hsite,hpos,htot,hi,_⟩ := Stream.independent_design hv' ht hp' hf'
  obtain ⟨_,_,_,hD,hr⟩ := Stream.curve_data ht hp' hf'
  obtain ⟨Z,_,_,F,P,Q,_,_,_,he,ha,hq⟩ :=
    Stream.attained_phase hv' (hp' t ht) (Stream.tangent_hermitian hD) hr
  have hl := Stream.lawInformation_eq (fun i => (hp' t ht i).1) hf' ha.test.bit_test.1
  refine ⟨⟨G,F,Z,P,Q,hg,hn,hfloor,hsite,hpos,htot,?_,ha,he,hq.trans_eq hl.symm⟩⟩
  exact hi.trans (Finset.sum_coe_sort I (fun i => jStar (S i) (f t i) (D i)))

end QuantumLearning.WordFamily

end

end Papers.quantum_learning_and_measurement
