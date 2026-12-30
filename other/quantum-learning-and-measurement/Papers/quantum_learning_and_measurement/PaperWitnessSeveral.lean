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

public import Papers.quantum_learning_and_measurement.PaperWitnessDevices
public import Papers.quantum_learning_and_measurement.PaperAuditSeveralSharp
public import Papers.quantum_learning_and_measurement.PaperAuditSeveralDimension

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! S7. Two separately adjustable binary sensors. The recorded outcome is
the address of the selected sensor and the bit it returned. -/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Papers.quantum_learning_and_measurement.Phase
open Matrix WordFamily WordBinary CombFactor StopBridge Reset.Precision
open RepeatedReadout WordDistance Reset.Ports
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

/-- The strict margin between 8.982 and 8.99 suffices for an exact finite lottery. -/
lemma simulation_margin {p : ℕ} {B : Procedures (Params p)} {F : Params p → ℝ}
    {Ω : Type} [Fintype Ω] {P : Ω → Params p → ℝ}
    (hs : ∀ v, ∃ z ∈ attainable B, √(F v) ≤ z v) (hn : ∀ v, 0 ≤ F v)
    (hp : LawBound P (fun v => 8.982 * F v)) : Simulation P B 8.99 := by
  refine ⟨hp.toLaw, by norm_num, ?_⟩
  intro Y g hy
  have hr := hp.risk_nonnegative Y
  apply finite_program hs (c := 9999/10000) (by norm_num) (by norm_num) (by positivity)
  intro v
  linarith only [hp.score hy v, mul_nonneg hr (hn v)]

/-- The intermediate bound for a specified experiment in the proof of S7. -/
theorem specified_margin {ι Ω : Type} {p r : ℕ} [DecidableEq ι] [Fintype Ω] [Nonempty Ω]
    {P : ι → List Port} {slots : Ω → Finset ι}
    {f : Params p → ∀ i, Sq (P i) ℂ} {D : ∀ i, Params p →L[ℝ] Sq (P i) ℂ}
    {A : Ω → Type} [∀ w, Fintype (A w)]
    {H : ∀ w, A w → Mat (Row (wiresOf P) (slots w))}
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (hp : ∀ x i, proc (portSpace (P i)) (f x i)) (hc : Test slots (spaces P) H)
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0)
    (hr : (matrix (experiment hc hp hf)).rank = r) (hr' : 0 < r) :
    ∃ (B : Type) (_ : Fintype B) (Q : StopBridge.Reference (Params p) B),
      Randomized (Apparatus slots P f) r B Q.Q ∧
        matrix (experiment hc hp hf) ≤ (8.99 * (r : ℝ)) • matrix Q := by
  let R := experiment hc hp hf
  let _ : ∀ i, Nonempty (wiresOf P i) := fun i => history_nonempty _ (ha i) (ho i)
  have hv : ∀ i, traceless (spaces P i) := fun i => portSpace_traceless _
  have hs := simulation_margin (Several.support slots hv hp hf)
    (fun v => benchmark_nonneg slots (spaces P) (f 0) (fun i => D i v))
    (bounded hc hv hp hf)
  obtain ⟨B,_,L,Z,W,hrand,hq,hj,hw⟩ := hs.vector (score_joint R) hr hr'
  obtain ⟨Q,hQ⟩ := represented (whole hf hrand) hq
  refine ⟨B,_,Q,?_,matrix_bound R Q (by positivity) ?_⟩
  · rw [hQ]
    cases hrand with
    | choose h₀ h => exact Randomized.choose h₀ (fun i => built ha ho hp (h i))
  · rw [hQ]
    exact compare R hq hj (by positivity) hw

end QuantumLearning.Several.Fisher

namespace QuantumLearning.PaperWitness.TwoSensors

open _root_.Papers.quantum_learning_and_measurement.Phase
open Matrix WordFamily WordBinary CombFactor StopBridge Several Several.Fisher
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

/-- Each device has a one-dimensional input and a binary output. -/
abbrev ports (_ : Fin 2) := Devices.P 0

/-- At sensor i the probability of a one, near the origin, is (1 + x i) / 2. -/
def family (x : Params 2) (i : Fin 2) : Sq (ports i) ℂ := Devices.state (x i) 0

/-- The two derivatives act on different coordinates. -/
def tangent (i : Fin 2) : Params 2 →L[ℝ] Sq (ports i) ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).smulRight (Devices.D 0)

lemma input (i : Fin 2) : inputDim (ports i) ≠ 0 := Devices.input 0
lemma output (i : Fin 2) : outputDim (ports i) ≠ 0 := Devices.output 0

lemma legal (x : Params 2) (i : Fin 2) : proc (portSpace (ports i)) (family x i) :=
  Devices.physical (x i) 0

lemma slope (v : Params 2) (i : Fin 2) :
    HasDerivAt (fun t : ℝ => family (t • v) i) (tangent i v) 0 := by
  have hd := (hasDerivAt_id' (0 : ℝ)).mul_const (v i)
  have ht : HasDerivAt (fun t : ℝ => Devices.state t 0) (Devices.D 0) (0 * v i) := by
    rw [zero_mul]
    exact Devices.tangent 0
  have hx := ht.scomp (0 : ℝ) hd
  rw [one_mul] at hx
  exact hx

/-- Draw either address with equal probability and read the bit in its standard basis. -/
def read (i : Fin 2) (b : Bool) : Mat (Row (wiresOf ports) (sensors i)) :=
  diagonal fun x => if x = (fun _ => (b,(),())) then (1/4 : ℂ) else 0

lemma weight (i : Fin 2) (b : Bool) (Y : ∀ i, Mat (wiresOf ports i)) :
    (read i b * Stream.tensor (onWord (sensors i) Y)).trace =
      (1/4 : ℂ) * Y i (b,(),()) (b,(),()) := by
  simp only [read, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Stream.tensor_apply, Finset.prod_eq_single (datum i)]
  · intro j _ hj
    exact (hj (Subtype.ext (Finset.mem_singleton.mp j.property))).elim
  · exact fun h => False.elim (h (Finset.mem_univ _))

lemma normalized : Test sensors (spaces ports) read := by
  constructor
  · intro i b
    rw [read, posSemidef_diagonal_iff]
    intro x
    split
    · exact Complex.nonneg_iff.mpr (by norm_num)
    · exact le_rfl
  intro Y hy
  have hw (i : Fin 2) :
      ∑ b, (read i b * Stream.tensor (onWord (sensors i) Y)).trace = (1/2 : ℂ) := by
    let B : Mat (Bool × Unit × Unit) := Y i
    have ht := Devices.measurement.2.2 B (hy i)
    rw [Matrix.trace_mul_comm] at ht
    rw [Matrix.sum_mul, Matrix.trace_sum] at ht
    simp only [weight, Fintype.sum_bool]
    norm_num [Devices.effects, Matrix.trace, Matrix.diagonal_mul,
      Fintype.sum_prod_type, Fintype.sum_bool, Devices.Bit] at ht
    change 1 / 4 * B (true,(),()) (true,(),()) + 1 / 4 * B (false,(),()) (false,(),()) = _
    linear_combination ht / 2
  simp only [hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- The benchmark experiment includes the random address in its classical record. -/
def reference := experiment (P := ports) (f := family) (D := tangent) normalized legal slope

lemma outcome (i : Fin 2) (b : Bool) (x : Params 2) (hx : x i ∈ Set.Ioo (-1 : ℝ) 1) :
    reference.Q ⟨i,b⟩ x = 1/4 + x i * (signBit b / 4) := by
  change rp (read i b) (Stream.tensor (onWord (sensors i) (family x))) = _
  rw [rp, weight]
  cases b <;> norm_num [family, Devices.state, hx, Devices.D, Devices.slope, Devices.Z,
    signBit, Complex.real_smul] <;> ring

lemma mass (i : Fin 2) (b : Bool) : reference.Q ⟨i,b⟩ 0 = 1/4 := by
  rw [outcome i b 0 (by norm_num)]
  simp

lemma response_at (i : Fin 2) (b : Bool) (v : Params 2) :
    reference.D ⟨i,b⟩ v = v i * (signBit b / 4) := by
  have hd := (hasDerivAt_id' (0 : ℝ)).mul_const (v i)
  have ht := (hd.mul_const (signBit b / 4)).const_add (1/4)
  rw [one_mul] at ht
  apply (reference.slope ⟨i,b⟩ v).unique
  apply ht.congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.preimage_mem_nhds
    (isOpen_Ioo.mem_nhds (show 0 * v i ∈ Set.Ioo (-1 : ℝ) 1 by norm_num))] with t ht'
  exact outcome i b (t • v) ht'

/-- Both coordinates are identifiable. Each is observed on half of the trials. -/
theorem information : matrix reference = (1/2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  simp only [matrix, Matrix.of_apply, StopBridge.Reference.form, Fintype.sum_sigma,
    Fintype.sum_bool, response_at, mass]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_two, axis, signBit, Pi.single_apply, Matrix.one_apply]

theorem rank : (matrix reference).rank = 2 := by
  rw [information, Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (by norm_num : (1/2 : ℝ) ≠ 0)), Matrix.rank_one,
    Fintype.card_fin]

/-- The lottery for a specified rank-two tester works in every direction. -/
theorem specified :
    ∃ (B : Type) (_ : Fintype B) (Q : B → Params 2 → ℝ),
      Reset.Precision.Randomized (Apparatus sensors ports family) 2 B Q ∧ StopBridge.Law Q ∧
      ∀ v, StopFilter.information (observe v reference.Q) ≤
        18 * StopFilter.information (observe v Q) := by
  have h := every_direction (P := ports) (f := family) (D := tangent)
    input output legal normalized slope rank (by decide)
  rw [show 9 * ((2 : ℕ) : ℝ) = 18 by norm_num] at h
  exact h

/-- At rank two the intermediate factor is 17.98. -/
theorem example_margin :
    ∃ (B : Type) (_ : Fintype B) (Q : StopBridge.Reference (Params 2) B),
      Reset.Precision.Randomized (Apparatus sensors ports family) 2 B Q.Q ∧
        matrix reference ≤ (17.98 : ℝ) • matrix Q := by
  have h := specified_margin (P := ports) (f := family) (D := tangent)
    input output legal normalized slope rank (by decide)
  rw [show 8.99 * ((2 : ℕ) : ℝ) = 17.98 by norm_num] at h
  exact h

/-- The single lottery chosen before the competing tester dominates this full-rank example. -/
theorem simultaneous :
    ∃ (B : Type) (_ : Fintype B) (Q : StopBridge.Reference (Params 2) B),
      Policy (Apparatus sensors ports family) 2000 B Q.Q ∧
      (1/2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ (18 : ℝ) • matrix Q ∧
      ∀ (A : Fin 2 → Type) [∀ w, Fintype (A w)]
        (H : ∀ w, A w → Mat (Row (wiresOf ports) (sensors w)))
        (hc : Test sensors (spaces ports) H),
        matrix (experiment hc legal slope) ≤ (18 : ℝ) • matrix Q := by
  obtain ⟨B,inst,Q,hq,h⟩ := Several.Fisher.universal (P := ports) (f := family) (D := tangent)
    input output legal sensors slope
  rw [show 9 * ((2 : ℕ) : ℝ) = 18 by norm_num] at h
  refine ⟨B,inst,Q,hq,?_,h⟩
  rw [← information]
  exact h (fun _ => Bool) read normalized

end QuantumLearning.PaperWitness.TwoSensors
end

end Papers.quantum_learning_and_measurement
