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

public import Papers.quantum_learning_and_measurement.WordBinaryUpper

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Compactness of the full family of effects

Normalization at the identity bounds the trace of each individual
effect. Padding by a one-dimensional positive operator then embeds every
effect in the projection of the compact trace-two slice. No assumption
on individual word probabilities is used.
-/

open Matrix Phase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace QuantumLearning.WordBinary
open WordFamily

private def corner (d : Type) [Fintype d] : Set (Mat d) :=
  toBlocks₁₁ '' {T : Mat (d ⊕ Unit) | T.PosSemidef ∧ T.trace.re = 2}

private theorem corner_compact (d : Type) [Fintype d] :
    IsCompact (corner d) := by
  classical
  exact (psd_trace_two_compact (n := d ⊕ Unit)).image
    (continuous_id.matrix_submatrix Sum.inl Sum.inl)

private theorem corner_mem {d : Type} [Fintype d] {A : Mat d}
    (ha : A.PosSemidef) (ht : A.trace.re ≤ 1) : A ∈ corner d := by
  classical
  let B := (2 - A.trace.re) • (1 : Mat Unit)
  have hb : B.PosSemidef := PosSemidef.one.smul (by linarith)
  have hl := ha.mul_mul_conjTranspose_same (fromRows (1 : Mat d) (0 : Matrix Unit d ℂ))
  have hr := hb.mul_mul_conjTranspose_same (fromRows (0 : Matrix d Unit ℂ) (1 : Mat Unit))
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul,
    fromRows_mul_fromCols] at hl hr
  refine ⟨fromBlocks A 0 0 B, ⟨?_, ?_⟩, rfl⟩
  · simpa [fromBlocks_add] using hl.add hr
  rw [trace_fromBlocks, Complex.add_re]
  simp [B, trace_smul]

variable {ι Ω : Type} {n : ι → Type} {R : Ω → Type} [Fintype Ω] [∀ w, Fintype (R w)]
  [∀ i, Fintype (n i)] [DecidableEq ι] [∀ i, DecidableEq (n i)]
  {slots : Ω → Finset ι} {S : Stream.Spaces n}
  {H : ∀ w, R w → Mat (Row n (slots w))}

theorem trace_bound (h : Test slots S H) (w : Ω) (y : R w) :
    (H w y).trace.re ≤ 1 := by
  have he := congrArg Complex.re (h.normalized (fun i => 1) (fun i => proc_one (S i)))
  simp only [Stream.tensor_one, Matrix.mul_one, Complex.re_sum, Complex.one_re] at he
  have hp (v : Ω) (b : R v) : 0 ≤ (H v b).trace.re :=
    (Complex.nonneg_iff.mp (h.positive v b).trace_nonneg).1
  rw [← he]
  have hs (v : Ω) : 0 ≤ ∑ b, (H v b).trace.re := Finset.sum_nonneg fun b _ => hp v b
  exact (Finset.single_le_sum (fun b _ => hp w b) (Finset.mem_univ y)).trans
    (Finset.single_le_sum (fun v _ => hs v) (Finset.mem_univ w))

theorem test_closed (slots : Ω → Finset ι) (S : Stream.Spaces n) (R : Ω → Type)
    [∀ w, Fintype (R w)] :
    IsClosed {H : ∀ w, R w → Mat (Row n (slots w)) | Test slots S H} := by
  let E := ∀ w, R w → Mat (Row n (slots w))
  have hc (w : Ω) (y : R w) : Continuous (fun H : E => H w y) :=
    (continuous_apply y).comp (continuous_apply w)
  have hp : IsClosed {H : E | ∀ w y, (H w y).PosSemidef} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun w => isClosed_iInter fun y =>
      isClosed_setOfPred_posSemidef.preimage (hc w y)
  have hn : IsClosed {H : E | ∀ V : ∀ i, Mat (n i), (∀ i, proc (S i) (V i)) →
      ∑ w, ∑ y, (H w y * Stream.tensor (onWord (slots w) V)).trace = 1} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun V => isClosed_iInter fun _ =>
      isClosed_eq (continuous_finsetSum _ fun w _ => continuous_finsetSum _ fun y _ => ?_)
        continuous_const
    exact ((hc w y).matrix_mul continuous_const).matrix_trace
  convert hp.inter hn using 1
  exact Set.ext fun _ => ⟨fun h => ⟨h.positive, h.normalized⟩, fun h => ⟨h.1, h.2⟩⟩

theorem test_compact (slots : Ω → Finset ι) (S : Stream.Spaces n) (R : Ω → Type)
    [∀ w, Fintype (R w)] :
    IsCompact {H : ∀ w, R w → Mat (Row n (slots w)) | Test slots S H} := by
  have hc : IsCompact {H : ∀ w, R w → Mat (Row n (slots w)) |
      ∀ w y, H w y ∈ corner (Row n (slots w))} :=
    isCompact_pi_infinite fun w => isCompact_pi_infinite fun _ => corner_compact _
  exact hc.of_isClosed_subset (test_closed slots S R) fun _ h w y =>
    corner_mem (h.positive w y) (trace_bound h w y)


end QuantumLearning.WordBinary
end

end Papers.quantum_learning_and_measurement
