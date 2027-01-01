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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputEffects

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A terminal measurement depending on an earlier fresh block record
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


namespace Output
variable {ζ α β : Type} [Fintype ζ] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
lemma sum_left (U : ι → Mat α) (V : Mat β) :
    (∑ i, U i) ⊗ₖ V = ∑ i, U i ⊗ₖ V := by
  ext
  simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.sum_mul]

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
lemma sum_right (U : Mat α) (V : ι → Mat β) :
    U ⊗ₖ (∑ i, V i) = ∑ i, U ⊗ₖ V i := by
  ext
  simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.mul_sum]

omit [DecidableEq α] [DecidableEq β] in
lemma product_rp (U X : Mat α) {H Y : Mat β} (hh : H.PosSemidef) (hy : Y.PosSemidef) :
    rp (U ⊗ₖ H) (X ⊗ₖ Y) = rp U X * rp H Y := by
  rw [rp,← Matrix.mul_kronecker_mul,trace_kronecker,Complex.mul_re,
    trace_im_zero hh.isHermitian hy.isHermitian,mul_zero,sub_zero]
  rfl

/-- `combine` is given by `∑ i, K z ⟨i,y⟩ ⊗ₖ H i`. -/
def combine (K : ζ → (Σ _ : ι, Ω) → Mat α) (H : ι → Mat β) (z : ζ) (y : Ω) :=
  ∑ i, K z ⟨i,y⟩ ⊗ₖ H i

variable {K : ζ → (Σ _ : ι, Ω) → Mat α} {H : ι → Mat β}

omit [Fintype Ω] [Fintype α] [Fintype β] in
theorem combined (hk : ∀ p, POVM (fun z => K z p)) (hh : POVM H) (y : Ω) :
    POVM (fun z => combine K H z y) := by
  refine ⟨fun z => posSemidef_sum _ (fun i _ =>
    ((hk ⟨i,y⟩).positive z).kronecker (hh.positive i)),?_⟩
  simp only [combine]
  rw [Finset.sum_comm]
  simp only [← sum_left,fun p => (hk p).total,← sum_right,hh.total,one_kronecker_one]

omit [Fintype ζ] [DecidableEq α] in
theorem combined_read (hh : POVM H) {Y : Mat β} (hy : Y.PosSemidef) (X : Mat α)
    (z : ζ) (K : ζ → (Σ _ : ι, Ω) → Mat α) (p : Ω → ℝ) :
    (∑ y, rp (combine K H z y) (X ⊗ₖ Y) * p y) =
    ∑ q : Σ _ : ι, Ω, rp (K z q) X * (rp (H q.1) Y * p q.2) := by
  rw [Fintype.sum_sigma,Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [combine,rp_comm,rp_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [rp_comm,product_rp _ _ (hh.positive i) hy,mul_assoc]

end Output

end Precision
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
