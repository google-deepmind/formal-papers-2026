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

public import Papers.quantum_learning_and_measurement.GuardedPhaseMeasurement
public import Papers.quantum_learning_and_measurement.GuardedPhaseSharp

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Optimality among protected coherences with a final measurement

Only the arm pair can change between panels. The complex output is the
product of the nominal multipliers. The final control measurement can
be any finite positive operator valued measurement. We also give an
unbiased two-outcome measurement attaining the optimum.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v d b : ι → ℝ} {Z : ι → Mat Wire}

/-- `protectedInfo` is given by `oneFisher E (state (coherence v Z)) (differential (slope v d
Z))`. -/
def protectedInfo {Ω : Type} [Fintype Ω] (v d : ι → ℝ) (Z : ι → Mat Wire) (E : Ω → Mat Q) :=
  oneFisher E (state (coherence v Z)) (differential (slope v d Z))

/-- `protectedValues` is given by `{j | ∃ (Z : ι → Mat Wire) (Ω : Type) (_ : Fintype Ω) (E : Ω →
Mat Q), (∀ i, cross channelSpace (Z i)) ∧ (∀ y, (E y).PosSemidef) ∧ (∑ y, E y) = 1 ∧ j =
protectedInfo v d Z E}`. -/
def protectedValues (v d : ι → ℝ) : Set ℝ :=
  {j | ∃ (Z : ι → Mat Wire) (Ω : Type) (_ : Fintype Ω) (E : Ω → Mat Q),
    (∀ i, cross channelSpace (Z i)) ∧ (∀ y, (E y).PosSemidef) ∧
      (∑ y, E y) = 1 ∧ j = protectedInfo v d Z E}

theorem coherence_trace (v : ι → ℝ) (Z : ι → Mat Wire) :
    coherence v Z = (Stream.tensor (nominal v) * Stream.tensor Z).trace := by
  rw [Stream.tensor_pair]
  rfl

theorem slope_trace (v d : ι → ℝ) (Z : ι → Mat Wire) :
    slope v d Z = (Stream.tangent (nominal v) (velocities v d) * Stream.tensor Z).trace := by
  rw [trace_mul_comm,Stream.tangent,Matrix.mul_sum,trace_sum]
  unfold slope productSlope multiplier
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Stream.trace_slot_mul,trace_mul_comm (Z i),mul_comm]
  apply congrArg ((velocities v d i * Z i).trace * ·)
  exact Finset.prod_congr rfl fun j _ => trace_mul_comm (channel (v j)) (Z j)

theorem protected_upper {Ω : Type} [Fintype Ω] {E : Ω → Mat Q}
    (hv : ∀ i, Valid (v i)) (hd : ∀ i, 0 ≤ d i)
    (hZ : ∀ i, cross channelSpace (Z i)) (hE : ∀ y, (E y).PosSemidef)
    (ht : ∑ y, E y = 1) :
    protectedInfo v d Z E ≤ (coherentValue d (lossRatios v))^2 := by
  obtain ⟨b,hb,h⟩ := coherence_controls hv hd hZ
  have hC (i : ι) : 0 < lossRatios v i := noise_pos (hv i)
  have hr : 0 ≤ response d (lossRatios v) b := div_nonneg
    (Finset.sum_nonneg fun i _ => mul_nonneg (hd i) (hb i).1) (normalizer_pos hC _).le
  exact (povm_bound (coherence_le hv hZ) h hE ht).trans (pow_le_pow_left₀ hr
    ((coherent_greatest hC d).2 ⟨b,hb,rfl⟩) 2)

theorem protected_realize (hv : ∀ i, Valid (v i)) (hb : b ∈ cube ι) (d : ι → ℝ) :
    ∃ (Z : ι → Mat Wire) (E : Bool → Mat Q),
      (∀ i, cross channelSpace (Z i)) ∧ (∀ y, (E y).PosSemidef) ∧ ∑ y, E y = 1 ∧
      (∀ y, rp (E y) (state (coherence v Z)) = 1/2) ∧
      protectedInfo v d Z E = (response d (lossRatios v) b)^2 := by
  choose Z hZ hz hs using fun i => phase_block (hv i) (hb i)
  obtain ⟨hc,hu⟩ := product_trace hz hs d
  rw [← coherence_trace] at hc
  rw [← slope_trace] at hu
  obtain ⟨E,hE,ht,hp,he⟩ := imaginary_measurement _ hc (slope v d Z)
  exact ⟨Z,E,hZ,hE,ht,hp,he.trans (congrArg (· ^ 2) hu)⟩

theorem protected_optimum (hv : ∀ i, Valid (v i)) (hd : ∀ i, 0 ≤ d i) :
    IsGreatest (protectedValues v d) ((coherentValue d (lossRatios v))^2) := by
  have hC (i : ι) : 0 < lossRatios v i := noise_pos (hv i)
  obtain ⟨b,hb,he⟩ := (coherent_greatest hC d).1
  obtain ⟨Z,E,hZ,hE,ht,_,ha⟩ := protected_realize hv hb d
  refine ⟨⟨Z,Bool,inferInstance,E,hZ,hE,ht,(congrArg (· ^ 2) he).symm.trans ha.symm⟩,?_⟩
  rintro _ ⟨Y,Ω,hΩ,F,hY,hF,h1,rfl⟩
  exact protected_upper hv hd hY hF h1

/-- The attained positive-simplex certificate, exact protected optimum,
and the sharp comparison for arbitrary joint testers. -/
theorem guarded_phase [Nonempty ι] (hv : ∀ i, Valid (v i)) (hd : ∀ i, 0 < d i) :
    let C := lossRatios v
    IsLeast (certificate d C '' simplex ι) (coherentValue d C) ∧
    IsGreatest (protectedValues v d) ((coherentValue d C)^2) ∧
    (coherentValue d C)^2 ≤ unrestricted v d ∧
    unrestricted v d ≤ relaxedValue d C ∧
    relaxedValue d C ≤ finiteFactor (Fintype.card ι) * (coherentValue d C)^2 ∧
    finiteFactor (Fintype.card ι) ≤ Real.exp 1 := by
  have hC (i : ι) : 0 < lossRatios v i := noise_pos (hv i)
  have h0 (i : ι) := (hd i).le
  obtain ⟨_,_,_,_,_,_,hmax,hmin⟩ := max_min hd hC
  obtain ⟨hl,hu,hf⟩ := finite_joint hv h0
  refine ⟨?_,protected_optimum hv h0,hl,hu,hf,finiteFactor_le_exp _⟩
  rw [coherentValue,hmax.csSup_eq]
  exact hmin

end QuantumLearning.GuardedPhase

end

end Papers.quantum_learning_and_measurement
