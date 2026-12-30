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

public import Papers.quantum_learning_and_measurement.CertAmplitude

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A channel-preserving change of Kraus representation

The new family has exactly the same unscaled Choi matrix and input
normalization. Its first Kraus matrix is the overlap-weighted sum.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.Certification
open Phase.UnitaryMemory

variable {D κ : Type} [Fintype D] [DecidableEq D] [Fintype κ]

theorem cert_refactor (K : κ → Mat D) (hk : ∑ j, (K j)ᴴ * K j = 1)
    {U : Mat D} (hu : Uᴴ * U = 1) {r : Ket D} (hr : ‖r‖ = 1) :
    ∃ H : Option (Option κ) → Mat D, H none = certAmplitude K U r ∧
      (∑ i, (H i)ᴴ * H i = 1) ∧ (∑ i, choiOp (H i) = ∑ j, choiOp (K j)) := by
  let H := certAugment K (certOverlap K U r) (certAmplitude K U r)
  have hp := cert_augment_pair K (cert_overlap_bound K hk hu hr) (certAmplitude K U r) rfl
  refine ⟨H,rfl,?_,?_⟩
  · rw [← hk]
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun b z => star (K b z i) * K b z j)]
    refine Finset.sum_congr rfl fun z _ => ?_
    simpa only [mul_comm] using hp z j z i
  · ext ⟨i,j⟩ ⟨k,l⟩
    rw [Matrix.sum_apply, Matrix.sum_apply]
    exact hp i j k l

theorem cert_contraction (K : κ → Mat D) (hk : ∑ j, (K j)ᴴ * K j = 1)
    {U : Mat D} (hu : Uᴴ * U = 1) {r : Ket D} (hr : ‖r‖ = 1) :
    ‖certAmplitude K U r‖ ≤ 1 := by
  obtain ⟨H,he,hh,_⟩ := cert_refactor K hk hu hr
  rw [← he]
  apply channel_norm_le
  apply echo_contract
  rw [← channelRest_gram hh]
  exact Matrix.posSemidef_sum _ fun _ _ => posSemidef_conjTranspose_mul_self _

theorem cert_choi_apply (U : Mat D) (X : Mat (D × D)) :
    echoAmplified (choiOp U) X = channelTarget U X := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [echoAmplified, choiOp, vecMulVec, choiKet, Pi.star_apply, RCLike.star_def,
    of_apply, channelTarget, channelTail, Matrix.mul_apply, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Fintype.sum_prod_type,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, conjTranspose_apply, star_ite, star_zero,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem cert_choi_amplify (K : κ → Mat D) (X : Mat (D × D)) :
    echoAmplified (∑ j, choiOp (K j)) X = channelAmplify K X := by
  have he : echoAmplified (∑ j, choiOp (K j)) X = ∑ j, echoAmplified (choiOp (K j)) X := by
    ext i j
    simp only [echoAmplified, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]
    conv_rhs =>
      rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [he]
  simp_rw [cert_choi_apply]
  rfl


end Phase.Certification

end

end Papers.quantum_learning_and_measurement
