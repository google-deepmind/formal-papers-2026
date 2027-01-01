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

public import Papers.quantum_learning_and_measurement.GuardedPhaseArms
public import Papers.quantum_learning_and_measurement.StreamFisherBit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact protected readout and joint comparison

The local constructions give a product of overlaps. A single measurement
in the imaginary quadrature is unbiased at the operating point. Its two
effects are a joint tester with exactly the desired Fisher information.
-/

open Matrix Phase Phase.Stream
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v d b : ι → ℝ} {Z : ι → Mat Wire}

/-- The full tangent has the same nominal product factor in every term. -/
theorem product_trace
    (hz : ∀ i, (channel (v i) * Z i).trace = (retained (v i) (b i) : ℂ))
    (hs : ∀ i, (phaseDerivative (v i) * Z i).trace =
      Complex.I * (b i : ℂ) * (retained (v i) (b i) : ℂ)) (d : ι → ℝ) :
    (Stream.tensor (nominal v) * Stream.tensor Z).trace.im = 0 ∧
    (Stream.tangent (nominal v) (velocities v d) * Stream.tensor Z).trace.im =
      response d (lossRatios v) b := by
  have hprod : (∏ i, retained (v i) (b i)) = (normalizer (lossRatios v) b)⁻¹ := by
    simp only [retained,normalizer,lossRatios,Finset.prod_inv_distrib]
  constructor
  · simp only [Stream.tensor_pair,nominal,hz,← Complex.ofReal_prod,Complex.ofReal_im]
  rw [trace_mul_comm,Stream.tangent,Matrix.mul_sum,trace_sum,Complex.im_sum,response,signal,
    div_eq_mul_inv,← hprod,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Stream.trace_slot_mul,trace_mul_comm (Z i),velocities,Matrix.smul_mul,trace_smul,
    Complex.real_smul,hs i,← mul_assoc, mul_assoc _ _ (∏ j ∈ Finset.univ.erase i,
      (Z j * nominal v j).trace)]
  have he : (∏ j ∈ Finset.univ.erase i, (Z j * nominal v j).trace) =
      ∏ j ∈ Finset.univ.erase i, (retained (v j) (b j) : ℂ) :=
    Finset.prod_congr rfl fun j _ => (trace_mul_comm _ _).trans (hz j)
  rw [he,Finset.mul_prod_erase _ (fun j => (retained (v j) (b j) : ℂ)) (Finset.mem_univ i),
    ← Complex.ofReal_prod]
  simp [-Complex.ofReal_prod]

theorem phase_bit (hv : ∀ i, Valid (v i)) (hb : b ∈ cube ι) (d : ι → ℝ) :
    ∃ (Z : ι → Mat Wire) (H K : Mat (ι → Wire)),
      (∀ i, cross channelSpace (Z i)) ∧
      Stream.joint (phaseSpaces ι) H K ∧
      (∀ Y, (∀ i, proc channelSpace (Y i)) →
        rp H (Stream.tensor Y) = phaseBit (-Complex.I) Y Z) ∧
      rp H (Stream.tensor (nominal v)) = 1/2 ∧ rp K (Stream.tensor (nominal v)) = 1/2 ∧
      rp H (Stream.tangent (nominal v) (velocities v d)) -
        rp K (Stream.tangent (nominal v) (velocities v d)) = response d (lossRatios v) b ∧
      Stream.fisher (bitEffects H K) (nominal v) (velocities v d) =
        (response d (lossRatios v) b)^2 := by
  choose Z hZ hz hs using fun i => phase_block (hv i) (hb i)
  obtain ⟨he,hder⟩ := product_trace hz hs d
  have hx : ∀ i, proc (phaseSpaces ι i) (nominal v i) := fun i => channel_proc (hv i)
  have hg (i : ι) : (velocities v d i).IsHermitian :=
    (phase_hermitian _).smul (IsSelfAdjoint.all _)
  obtain ⟨H,K,hj,hy,h0,h1,ht,hf⟩ :=
    imaginary_bit hx hg (fun i _ => phase_total (v i) (d i)) hZ he
  rw [hder] at ht hf
  exact ⟨Z,H,K,hZ,hj,hy,h0,h1,ht,hf⟩

theorem response_le_unrestricted (hv : ∀ i, Valid (v i)) (hd : ∀ i, 0 ≤ d i)
    (hb : b ∈ cube ι) : (response d (lossRatios v) b)^2 ≤ unrestricted v d := by
  obtain ⟨_,H,K,_,hj,_,_,_,_,he⟩ := phase_bit hv hb d
  obtain ⟨hH,ht⟩ := hj.bit_test
  have hB : BddAbove (jointValues (phaseSpaces ι) (nominal v) (velocities v d)) := by
    refine ⟨relaxedValue d (lossRatios v),?_⟩
    rintro _ ⟨m,G,hG,hN,rfl⟩
    exact fisher_relaxed (D := fun i => phaseDerivative (v i)) hG hN
      (fun i => channel_proc (hv i)) (fun i => phase_gauges (hv i)) hd
      (fun i => noise_pos (hv i))
  exact he.symm.trans_le (le_csSup hB (fisher_mem hH ht (nominal v) (velocities v d)))

theorem joint_sandwich (hv : ∀ i, Valid (v i)) (hd : ∀ i, 0 ≤ d i) :
    (coherentValue d (lossRatios v))^2 ≤ unrestricted v d ∧
    unrestricted v d ≤ relaxedValue d (lossRatios v) ∧
    relaxedValue d (lossRatios v) ≤ Real.exp 1 * (coherentValue d (lossRatios v))^2 := by
  have hC (i : ι) : 0 < lossRatios v i := noise_pos (hv i)
  obtain ⟨b,hb,he⟩ := (coherent_greatest hC d).1
  refine ⟨?_,unrestricted_upper hv hd,factor_e hd hC⟩
  rw [← he]
  exact response_le_unrestricted hv hd hb

end QuantumLearning.GuardedPhase

end

end Papers.quantum_learning_and_measurement
