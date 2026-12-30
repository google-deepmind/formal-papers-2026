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

public import Papers.quantum_learning_and_measurement.StopBridgeRadiusLimit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

variable {K : Matrix B (Slots m D × A) ℂ} {f : ℂ → Mat D}
  {U Z : Mat D} {t : ℂ}

omit [DecidableEq B] [Fintype B] in
lemma probes_insertion (K : Matrix B (Slots m D × A) ℂ) (U Z : Mat D) (i : Fin m) :
    probes K (Function.update (fun _ => U) i Z) =
      channelBranch K U i * channelEmbed Z := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  change act _ x = act _ x
  rw [probes_act,channelEmbed_act,channelPin_branch,← Matrix.mulVec_mulVec]
  have he : (fun s : Slots m D => ∏ j, choiKet (Function.update (fun _ => U) i Z j) (s j)) =
      attachSlot i U *ᵥ choiKet Z := by
    funext s
    rw [echo_update_product,attach_apply,mul_comm]
  rw [echoProduct,he]

omit [DecidableEq B] in
theorem amplitude_average (hm : 0 < m) (ht : ChannelTest K) (U Z : Mat D) :
    (amplitude ht).linearDeriv (fun _ => U) (fun _ => Z) =
      (m:ℂ) • (channelMean K U * channelEmbed Z) := by
  rw [ContinuousMultilinearMap.linearDeriv_apply,channelMean,matrixMean,Matrix.smul_mul,
    smul_smul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'),one_smul,Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => probes_insertion K U Z i

omit [DecidableEq B] in
theorem amplitude_derivative (hm : 0 < m) (ht : ChannelTest K) (hf : HasDerivAt f Z t) :
    HasDerivAt (fun z => channelOutput K (f z))
      ((m:ℂ) • (channelMean K (f t) * channelEmbed Z)) t := by
  have h : HasDerivAt (fun z => fun _ : Fin m => f z) (fun _ => Z) t :=
    hasDerivAt_pi.mpr (fun _ => hf)
  have hh := ((amplitude ht).hasFDerivAt _).comp_hasDerivAt t h
  rw [amplitude_average hm] at hh
  exact hh

theorem power_derivative (hm : 0 < m) (hu : Uᴴ * U = 1) (h : f t = U)
    (hf : HasDerivAt f Z t) :
    HasDerivAt (fun z => pureGate m U (f z)) ((m:ℂ) • Z) t := by
  have hh := ((hf.mul_const Uᴴ).fun_pow' (m - 1)).fun_mul hf
  simp only [h,mul_eq_one_comm.mp hu,one_pow,Matrix.one_mul,Matrix.mul_one,
    Finset.sum_const,Finset.card_range,Matrix.smul_mul,Matrix.mul_assoc,hu] at hh
  rw [Nat.cast_smul_eq_nsmul,show m • Z = (m - 1) • Z + Z by
    rw [← succ_nsmul,Nat.sub_add_cancel hm]]
  exact hh

end Phase.Radius
end

end Papers.quantum_learning_and_measurement
