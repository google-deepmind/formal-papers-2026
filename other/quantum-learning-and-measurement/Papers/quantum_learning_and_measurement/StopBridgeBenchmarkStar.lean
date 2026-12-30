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

public import Papers.quantum_learning_and_measurement.StopBridgeProjection

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}
open Phase.UnitaryMemory

open QuantumLearning.CombFactor
namespace Star
variable {m : ℕ}

/-- `benchmark` is given by `(1/(4*(m:ℝ)^2) : ℝ) • 1`. -/
def benchmark (p m : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  (1/(4*(m:ℝ)^2) : ℝ) • 1

theorem all_full (p m : ℕ) :
    precision p (List.replicate m p) = p * ((m:ℝ)+1)^2 := by
  have h := (lossless_iff p (List.replicate m p)).mpr
    (fun k hk => (List.eq_of_mem_replicate hk).ge)
  simpa only [List.length_replicate] using h

theorem maximum_record (hp : 0 < p) (m : ℕ) :
    ∃ (H : Type) (_ : Fintype H) (J : H → Mat (Slots (m+1) (Direction p)))
      (T : Fin p → H → ℝ),
      JointTester J ∧ Observed (List.replicate m p) (fun a θ => outputLaw J (U p) θ a) ∧
      Estimates (outputLaw J (U p)) T 1 (benchmark p (m+1)) ∧
      infoMatrix (fun a θ => outputLaw J (U p) θ a) = (4*((m:ℝ)+1)^2) • 1 := by
  have hs := record hp (List.replicate m p)
  rw [List.length_replicate,all_full,mul_div_cancel_left₀ _ (by positivity)] at hs
  simpa only [benchmark,Nat.cast_add,Nat.cast_one] using hs

theorem joint (hp : 0 < p) (m : ℕ) (μ : Params p) :
    JointReports (m+1) (U p) μ 1 (benchmark p (m+1)) := by
  obtain ⟨H,hH,J,T,hj,_,he,_⟩ := maximum_record hp m
  obtain ⟨Y,hm,hg,hv,_⟩ := he.translate (output_normalized hj (sensor _)) μ
  exact ⟨H,hH,J,Y,hj,hm,hg,hv⟩

theorem necessity (hp : 0 < p) (m : ℕ) :
    ∃ (H : Type) (_ : Fintype H) (J : H → Mat (Slots (m+1) (Direction p))),
      JointTester J ∧ (infoMatrix (fun a θ => outputLaw J (U p) θ a)).rank = p ∧
      ∀ {ks : List ℕ}, ks.length = m →
      ∀ {Ω : Type} [Fintype Ω] {P : Ω → Params p → ℝ}, Observed ks P →
      infoMatrix P = infoMatrix (fun a θ => outputLaw J (U p) θ a) → ∀ k ∈ ks, p ≤ k := by
  obtain ⟨H,hH,J,_,hj,_,_,hi⟩ := maximum_record hp m
  refine ⟨H,hH,J,hj,?_,?_⟩
  · rw [hi,Matrix.rank_of_isUnit,Fintype.card_fin]
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_smul,Matrix.det_one,mul_one,isUnit_iff_ne_zero]
    positivity
  intro ks hm Ω hΩ P ho he
  apply ho.full_required
  rw [traceFI,he,hi,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,smul_eq_mul,hm]
  exact le_of_eq (by ring)

end Star
end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
