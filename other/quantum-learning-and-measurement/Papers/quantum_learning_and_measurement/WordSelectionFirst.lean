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

public import Papers.quantum_learning_and_measurement.WordSelectionSingle

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An initial upper bound from independently measured devices
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate

open WordFamily WordArms WordContour

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, Nonempty (n i)] {slots : Ω → Finset ι} {S : Stream.Spaces n}
    {X Y D : ∀ i, Mat (n i)} {α : ℝ} {s m : ℕ}

variable {V U : ∀ i, Mat (n i)}
    (hv : ∀ i, traceless (S i)) (hx : ∀ i, proc (S i) (X i))
    (hV : ∀ i, X i = V i * (V i)ᴴ)
    (hD : ∀ i, D i = U i * (V i)ᴴ + V i * (U i)ᴴ)

/-- `weights` is given by `jStar (S i) (X i) (D i)`. -/
def weights (S : Stream.Spaces n) (X D : ∀ i, Mat (n i)) (i : ι) : ℝ :=
  jStar (S i) (X i) (D i)

include hv hV hD in
lemma weights_nonneg (i : ι) : 0 ≤ weights S X D i := by
  have h := regular_fraction (hv i) (hV i) ⟨U i,hD i⟩
  exact le_trans (mul_nonneg (by norm_num) (jOne_nonneg (hv i) (hV i) (hD i))) h

include hv hx hV hD in
theorem phase_warm (I : Finset ι) :
    Stream.rSigma (onWord I S) (onWord I X) (onWord I D) ^ 2 ≤
      (I.card:ℝ) * (2 * ∑ i ∈ I, weights S X D i) := by
  obtain ⟨Z, hz, he⟩ := (Stream.rSigma_greatest (V:=onWord I S) (X:=onWord I X)
    (fun i => hv i) (fun i => hx i) (onWord I D)).1
  rw [← he, Stream.phaseScore, mul_pow]
  have h₀ := Stream.listLoss_nonneg (V:=onWord I S) (X:=onWord I X)
    (fun i => hx i) hz.1
  have hc := hz.2.2
  have ht : (1 - Stream.listLoss (onWord I X) Z / 3)^3 ≤ 1 :=
    pow_le_one₀ (by linarith) (by linarith)
  refine (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀
    (pow_nonneg (by linarith) 3) ht)).trans ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I)
    (fun _ => (1:ℝ)) (fun i => (D i * Z i).trace.im)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul,
    mul_one, Finset.card_univ, Fintype.card_coe] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [← Finset.sum_coe_sort I (weights S X D), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := slope_bound (hx i) (hV i) (hD i) (hz.1 i) (hz.2.1 i)
  have h2 := regular_fraction (hv i) (hV i) ⟨U i, hD i⟩
  unfold weights
  linarith only [h1,h2,sq_nonneg (D i * Z i).trace.im]

end QuantumLearning.WordSelection


end

end Papers.quantum_learning_and_measurement
