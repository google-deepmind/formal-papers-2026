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

public import Papers.quantum_learning_and_measurement.ResetBridgeTrim

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A compact set of one-copy responses, including singular processes

Congruence by the nominal amplitude puts both moments on a trace-two
slice. Padding the second diagonal block uses any unused variance.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}

open QuantumLearning.StopBridge
open scoped Kronecker
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → Mat n} {A : E →L[ℝ] Mat n} {v : E}
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]
variable {L : Set (List ℕ)} {l : List ℕ} {P : Ω → E → ℝ}


variable {U G F K T Y Z W : Mat n}


/-- `compressed` has type `Set (Mat (n ⊕ n))` in A compact set of one-copy responses, including
singular processes. -/
def compressed (V : Submodule ℝ (Mat n)) (X U G : Mat n) : Set (Mat (n ⊕ n)) :=
  {Q | Q.PosSemidef ∧ Q.trace.re = 2} ∩
  {Q | Q.toBlocks₁₁ ∈ regularTests V ∧
    (complete U G Q.toBlocks₁₂).IsHermitian ∧
    complete U G Q.toBlocks₁₂ * U = Q.toBlocks₁₂ ∧ rp X (complete U G Q.toBlocks₁₂) = 0}

/-- `compactReports` is given by `(fun Q : Mat (n ⊕ n) => complete U G Q.toBlocks₁₂) '' compressed
V X U G`. -/
def compactReports (V : Submodule ℝ (Mat n)) (X U G : Mat n) : Set (Mat n) :=
  (fun Q : Mat (n ⊕ n) => complete U G Q.toBlocks₁₂) '' compressed V X U G

theorem compact_reports (V : Submodule ℝ (Mat n)) (X U G : Mat n) :
    IsCompact (compactReports V X U G) := by
  have ht : Continuous (fun Q : Mat (n ⊕ n) => Q.toBlocks₁₂) :=
    continuous_id.matrix_submatrix Sum.inl Sum.inr
  have hc := (complete_continuous U G).comp ht
  apply IsCompact.image _ hc
  apply psd_trace_two_compact.inter_right
  rw [Set.ofPred_and,Set.ofPred_and,Set.ofPred_and]
  exact ((regular_compact V).isClosed.preimage
    (show Continuous (fun Q : Mat (n ⊕ n) => Q.toBlocks₁₁) from
      continuous_id.matrix_submatrix Sum.inl Sum.inl)).inter
    ((isClosed_eq hc.matrix_conjTranspose hc).inter
      ((isClosed_eq (hc.matrix_mul continuous_const) ht).inter
        (isClosed_eq ((continuous_rp X).comp hc) continuous_const)))

omit [DecidableEq n] [Nonempty n] in
lemma same_center (hp : (U * G).IsHermitian) (hu : U * G * U = U) (hk : K.IsHermitian)
    (hx : X = U * Uᴴ) :
    rp X (complete U G (K*U)) = rp X K := by
  rw [hx,rp,rp,trace_mul_cycle,trace_mul_cycle U,(complete_mul hp hu hk).2]

omit [Nonempty n] in
theorem compress (hp : (U * G).IsHermitian) (hu : U * G * U = U) (hx : X = U * Uᴴ)
    (hf : F ∈ regularTests V) (hb : (fromBlocks F K K Y).PosSemidef)
    (hm : rp X K = 0) (hy : rp X Y ≤ 1) :
    complete U G (K*U) ∈ compactReports V X U G := by
  have hk := (moment_swap hb).1
  let P := Uᴴ*Y*U + (1-rp X Y) • F
  have hf' : tester V F := hf.1
  have hc : (fromBlocks F (K*U) (Uᴴ*K) P).PosSemidef := by
    have h := hb.conjTranspose_mul_mul_same
      (fromBlocks (1 : Mat n) (0 : Mat n) (0 : Mat n) U)
    simp only [fromBlocks_conjTranspose,fromBlocks_multiply,conjTranspose_zero,
      conjTranspose_one,mul_zero,zero_mul,add_zero,zero_add,mul_one,one_mul] at h
    have h' := block_diag_psd (PosSemidef.zero (n := n) (R := ℂ))
      (hf'.1.smul (sub_nonneg.mpr hy))
    simpa only [P,fromBlocks_add,add_zero] using h.add h'
  have ht : P.trace.re = 1 := by
    have he : (Uᴴ*Y*U).trace.re = rp X Y := by
      rw [trace_mul_cycle,hx,rp]
    rw [show P = _ from rfl,trace_add,Complex.add_re,trace_smul,Complex.smul_re,hf'.trace,
      Complex.one_re,smul_eq_mul,he]
    ring
  have he : (fromBlocks F (K*U) (Uᴴ*K) P).trace.re = 2 := by
    rw [trace_fromBlocks,hf'.trace,Complex.add_re,Complex.one_re,ht]
    norm_num
  exact ⟨_,⟨⟨hc,he⟩,hf,(complete_mul hp hu hk).1,(complete_mul hp hu hk).2,
    (same_center hp hu hk hx).trans hm⟩,rfl⟩

end Precision
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
