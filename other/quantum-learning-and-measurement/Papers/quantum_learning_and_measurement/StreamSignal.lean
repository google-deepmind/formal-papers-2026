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

public import Papers.quantum_learning_and_measurement.StreamSignalMix

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Binary comparison for a list of different devices

The grid witness is the only optimization input. Midpoint rotation,
optional reflection and a mixture with a local tester produce one list
of feasible cross blocks. The certified quantity is half the gap of
the two product coherences.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Stream

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type}
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {V : Spaces n}
  {X Y W F : ∀ i, Mat (n i)} {k : ℝ}

omit [DecidableEq ι] in
/-- Any local testers may be used for the idle branches. -/
theorem signal_from_testers (hf : ∀ i, tester (V i) (F i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i))
    (hk : 0 ≤ k) (hk' : k ≤ 50 / 33) (hw : ∀ i, cross (V i) (W i))
    (h : k * (11 / 32 + ∑ i, (1 - rp (mid (X i) (Y i)) (W i))) ≤
      ‖∑ i, ((Y i - X i) * W i).trace‖) :
    ∃ Z : ∀ i, Mat (n i), (∀ i, cross (V i) (Z i)) ∧
      33/400 * k ≤ ‖(∏ i, (Y i * Z i).trace) - ∏ i, (X i * Z i).trace‖ / 2 := by
  classical
  let c := fun i => (mid (X i) (Y i) * W i).trace
  let w := fun i => ((Y i - X i) * W i).trace
  choose u hu hc using fun i => align (c i)
  let x := fun i => u i * w i
  let d := fun i => 1 - ‖c i‖
  let Z := fun i => u i • W i
  have hd (i : ι) : 0 ≤ d i := sub_nonneg.mpr ((hw i).disk ((hx i).mid (hy i)))
  have hz (i : ι) : cross (V i) (Z i) := (hw i).rotate (hu i)
  have hm (i : ι) : (mid (X i) (Y i) * Z i).trace = 1 - (d i : ℂ) := by
    unfold Z d
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one,
      sub_sub_cancel]
    exact hc i
  have hδ (i : ι) : ((Y i - X i) * Z i).trace = x i := by
    unfold Z
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
  have hside (I : Finset ι) (hI : 33/400 * k ≤ groupGap I x d) :
      ∃ A : ∀ i, Mat (n i), (∀ i, cross (V i) (A i)) ∧
        33/400 * k ≤ ‖(∏ i, (Y i * A i).trace) - ∏ i, (X i * A i).trace‖ / 2 := by
    choose Q hQ hm' hδ' using fun i => signal_reflection (hx i) (hy i) (hz i) (hm i) (hδ i)
    obtain ⟨h₀,h₁,_,_⟩ := signalScale_bounds (∑ i ∈ I, ‖x i‖) (∑ i ∈ I, d i)
    obtain ⟨A,hA,he⟩ := signal_realized hx hy hf hQ hd hm' hδ' I h₀ h₁
    exact ⟨A,hA,hI.trans_eq he.symm⟩
  rcases three_signals (x := x) (w := w) hk hk' hu hc (fun _ => rfl)
    (fun _ => rfl) hd h with h₁|h₂|h₃
  · exact hside _ h₁
  · exact hside _ h₂
  · obtain ⟨A,hA,he⟩ := signal_realized hx hy hf hz hd hm hδ Finset.univ zero_le_one le_rfl
    exact ⟨A,hA,h₃.trans_eq he.symm⟩

variable [∀ i, Nonempty (n i)]

omit [DecidableEq ι] in
/-- The three tests retain at least 33 k / 400 of acceptance contrast. -/
theorem signal_lower (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i))
    (hk : 0 ≤ k) (hk' : k ≤ 50 / 33) (hw : ∀ i, cross (V i) (W i))
    (h : k * (11 / 32 + ∑ i, (1 - rp (mid (X i) (Y i)) (W i))) ≤
      ‖∑ i, ((Y i - X i) * W i).trace‖) :
    ∃ Z : ∀ i, Mat (n i), (∀ i, cross (V i) (Z i)) ∧
      33/400 * k ≤ ‖(∏ i, (Y i * Z i).trace) - ∏ i, (X i * Z i).trace‖ / 2 := by
  classical
  exact signal_from_testers (fun i => uniform_tester (hv i)) hx hy hk hk' hw h

/-- The list grid guarantee gives the stated one-eighth comparison. -/
theorem signal_eighth (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i))
    (hk : 0 ≤ k) (hk' : k ≤ 50 / 33) (hw : ∀ i, cross (V i) (W i))
    (h : k * (11 / 32 + ∑ i, (1 - rp (mid (X i) (Y i)) (W i))) ≤
      ‖∑ i, ((Y i - X i) * W i).trace‖)
    (ht : tAll V X Y ≤ 33 / 50 * k) :
    ∃ Z : ∀ i, Mat (n i), (∀ i, cross (V i) (Z i)) ∧
      tAll V X Y / 8 ≤ ‖(∏ i, (Y i * Z i).trace) - ∏ i, (X i * Z i).trace‖ / 2 := by
  obtain ⟨Z,hz,hg⟩ := signal_lower hv hx hy hk hk' hw h
  exact ⟨Z,hz,le_trans (by linarith only [ht]) hg⟩


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
