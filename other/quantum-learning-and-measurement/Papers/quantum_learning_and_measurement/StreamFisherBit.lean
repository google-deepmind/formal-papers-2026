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

public import Papers.quantum_learning_and_measurement.StreamFisherMix
public import Papers.quantum_learning_and_measurement.StreamBinary
public import Papers.quantum_learning_and_measurement.PhaseParityTangent

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The imaginary quadrature on a heterogeneous list

The two reference probabilities are 1/2. Their signed derivative is the
imaginary part of the pairing of the list tangent with the product block.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Stream

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type}
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {V : Spaces n} {X D F G Z : ∀ i, Mat (n i)} {H K : Mat (∀ i, n i)}

/-- `bitEffects` is given by `fun b => if b then H else K`. -/
def bitEffects (H K : Mat (∀ i, n i)) : Bool → Mat (∀ i, n i) :=
  fun b => if b then H else K

lemma joint.bit_test (hj : joint V H K) :
    (∀ b, (bitEffects H K b).PosSemidef) ∧ normalized V (∑ b, bitEffects H K b) := by
  rw [show (∑ b, bitEffects H K b) = H + K by simp [bitEffects]]
  refine ⟨?_,hj.2.2⟩
  intro b
  cases b
  · exact hj.2.1
  · exact hj.1

lemma tangent_zero (hd : ∀ i, (D i).IsHermitian)
    (hr : ∀ i T, tester (V i) T → rp T (D i) = 0) (hf : ∀ i, tester (V i) (F i))
    (X : ∀ i, Mat (n i)) :
    rp (tensor F) (tangent X D) = 0 := by
  rw [rp,tangent,Matrix.mul_sum,trace_sum,Finset.sum_eq_zero,Complex.zero_re]
  intro i _
  rw [trace_slot_mul,trace_mul_comm (F i) (D i),zero_total_trace hd hr hf,zero_mul]

omit [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] in
lemma tangent_isHermitian (hx : ∀ i, (X i).IsHermitian) (hd : ∀ i, (D i).IsHermitian) :
    (tangent X D).IsHermitian := by
  rw [Matrix.IsHermitian,tangent,conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [slot_adj_of_hermitian hx,(hd i).eq]

lemma tester_rp_tensor (hf : ∀ i, tester (V i) (F i)) (hx : ∀ i, proc (V i) (X i)) :
    rp (tensor X) (tensor F) = 1 := by
  rw [rp_comm,rp,testers_normalized hf _ hx,Complex.one_re]

lemma quadrature_joint (hf : ∀ i, tester (V i) (F i)) (hg : ∀ i, tester (V i) (G i))
    (hb : ∀ i, (fromBlocks (F i) (Z i) (Z i)ᴴ (G i)).PosSemidef) {u : ℂ}
    (hu : u * conj u = 1) :
    joint V (quadrature (tensor F) (tensor Z) (tensor G) u)
      (quadrature (tensor F) (tensor Z) (tensor G) (-u)) := by
  have hp := block_psd hb
  have hn : (-u) * conj (-u) = 1 := by simpa using hu
  refine ⟨quadrature_psd hp hu,quadrature_psd hp hn,?_⟩
  rw [quadrature_sum]
  intro Y hy
  rw [Matrix.smul_mul,add_mul,trace_smul,trace_add,
    testers_normalized hf _ hy,testers_normalized hg _ hy,Complex.real_smul]
  norm_num

/-- Exact imaginary readout with all effects fixed independently of the running input Y. -/
theorem imaginary_bit (hx : ∀ i, proc (V i) (X i)) (hd : ∀ i, (D i).IsHermitian)
    (hr : ∀ i T, tester (V i) T → rp T (D i) = 0) (hz : ∀ i, cross (V i) (Z i))
    (he : (tensor X * tensor Z).trace.im = 0) :
    ∃ H K, joint V H K ∧
      (∀ Y, (∀ i, proc (V i) (Y i)) → rp H (tensor Y) = phaseBit (-Complex.I) Y Z) ∧
      rp H (tensor X) = 1/2 ∧ rp K (tensor X) = 1/2 ∧
      rp H (tangent X D) - rp K (tangent X D) = (tangent X D * tensor Z).trace.im ∧
      fisher (bitEffects H K) X D = (tangent X D * tensor Z).trace.im ^ 2 := by
  choose F G hf hg hb using hz
  let u := -Complex.I
  have hu : u * conj u = 1 := by simp [u]
  let H := quadrature (tensor F) (tensor Z) (tensor G) u
  let K := quadrature (tensor F) (tensor Z) (tensor G) (-u)
  have hj : joint V H K := quadrature_joint hf hg hb hu
  have hY (Y : ∀ i, Mat (n i)) (hy : ∀ i, proc (V i) (Y i)) :
      rp H (tensor Y) = (1 + (u * (tensor Y * tensor Z).trace).re)/2 :=
    quadrature_rp (tester_rp_tensor hf hy) (tester_rp_tensor hg hy)
      (tensor_psd fun i => (hy i).1).isHermitian
  have h₀ : rp H (tensor X) = 1/2 := by rw [hY X hx]; simp [u,he]
  have h₁ : rp K (tensor X) = 1/2 := by linarith only [hj.rp_sum hx,h₀]
  have hdif : rp H (tangent X D) - rp K (tangent X D) =
      (tangent X D * tensor Z).trace.im := by
    unfold H K
    rw [quadrature_difference (tangent_isHermitian (fun i => (hx i).1.isHermitian) hd)]
    simp [u]
  have hsum : rp H (tangent X D) + rp K (tangent X D) = 0 := by
    rw [rp_comm,rp_comm K,← rp_add]
    unfold H K
    rw [quadrature_sum,rp_smul,rp_add,rp_comm _ (tensor F),rp_comm _ (tensor G),
      tangent_zero hd hr hf,tangent_zero hd hr hg]
    norm_num
  refine ⟨H,K,hj,fun Y hy => by rw [hY Y hy,tensor_pair]; rfl,h₀,h₁,hdif,?_⟩
  rw [fisher,Fintype.sum_bool]
  change rp H (tangent X D)^2 / rp H (tensor X) + rp K (tangent X D)^2 / rp K (tensor X) = _
  rw [h₀,h₁,← hdif]
  nlinarith only [congrArg (fun z : ℝ => z^2) hsum]


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
