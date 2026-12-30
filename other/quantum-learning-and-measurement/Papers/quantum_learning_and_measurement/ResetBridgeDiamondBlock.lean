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

public import Papers.quantum_learning_and_measurement.ResetBridgeUnmeasured

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Trace norm from a positive block matrix
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Testing

namespace Diamond

open QuantumLearning.Block.Lower

universe u v w
variable {n : Type u} [Fintype n] [DecidableEq n]
  {e : Type v} [Fintype e] {f : Type w} [Fintype f]
  {P X Q : Mat n}


omit [Fintype n] [DecidableEq n] [Fintype e] in
lemma rows_star (A B : Matrix n e ℂ) :
    (fromRows A B)ᴴ = fromCols Aᴴ Bᴴ := by
  ext i j
  cases j <;> rfl

omit [Fintype n] [DecidableEq n] in
lemma rows_psd (A B : Matrix n e ℂ) :
    (fromBlocks (A*Aᴴ) (A*Bᴴ) (B*Aᴴ) (B*Bᴴ)).PosSemidef := by
  rw [← fromRows_mul_fromCols,← rows_star]
  exact posSemidef_self_mul_conjTranspose _

theorem off_diagonal (hb : (fromBlocks P X Xᴴ Q).PosSemidef) :
    traceNorm X ≤ (P.trace.re + Q.trace.re)/2 := by
  obtain ⟨K,hk,he⟩ := trace_dual X
  have h₁ : K * star K ≤ 1 := by
    apply (IsSelfAdjoint.le_algebraMap_norm_self _ (.mul_star_self K)).trans
    have hn : ‖K * star K‖ ≤ 1 := by
      apply (norm_mul_le _ _).trans
      rw [norm_star]
      exact (mul_le_of_le_one_right (norm_nonneg _) hk).trans hk
    simpa only [map_one] using algebraMap_mono (Mat n) hn
  have hc : (_root_.Papers.quantum_learning_and_measurement.Phase.cost 1 K).PosSemidef := by
    rw [star_eq_conjTranspose] at h₁
    have h := (rows_psd (1 : Mat n) (-K)).add
      (block_diag_psd PosSemidef.zero (Matrix.le_iff.mp h₁))
    simpa [_root_.Papers.quantum_learning_and_measurement.Phase.cost,fromBlocks_add] using h
  have h := rp_nonneg hc hb
  rw [rp_cost] at h
  change rp K X = traceNorm X at he
  linarith

theorem input_block (X : Mat n) :
    ∃ P Q : Mat n, (fromBlocks P X Xᴴ Q).PosSemidef ∧
      P.trace.re = traceNorm X ∧ Q.trace.re = traceNorm X := by
  obtain ⟨V,_,hl,hr⟩ := polar X
  let T := CFC.abs X
  have hp : T.PosSemidef := nonneg_iff_posSemidef.mp (CFC.abs_nonneg _)
  refine ⟨V*T*Vᴴ,T,?_,?_,rfl⟩
  · have h := hp.mul_mul_conjTranspose_same (fromRows V (1 : Mat n))
    rw [fromRows_mul,rows_star,fromRows_mul_fromCols,conjTranspose_one,one_mul,mul_one,mul_one] at h
    have he : Xᴴ = T*Vᴴ := by
      rw [← hr,conjTranspose_mul]
      exact congrArg (· * Vᴴ) hp.isHermitian.eq
    change V*T = X at hr
    rwa [he,← hr]
  · change V*T = X at hr
    rw [hr,trace_mul_comm,← star_eq_conjTranspose,hl]
    rfl

omit [DecidableEq n] in
theorem split_rows (hb : (fromBlocks P X Xᴴ Q).PosSemidef) :
    ∃ A B : Matrix n (n ⊕ n) ℂ, P = A*Aᴴ ∧ X = A*Bᴴ ∧ Q = B*Bᴴ := by
  classical
  obtain ⟨D,hd⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hb.nonneg
  refine ⟨D.toRows₁,D.toRows₂,?_⟩
  rw [star_eq_conjTranspose,← fromRows_toRows D, rows_star, fromRows_mul_fromCols,
    fromBlocks_inj] at hd
  exact ⟨hd.1,hd.2.1,hd.2.2.2⟩

end Diamond
end QuantumLearning.Reset.Testing

end

end Papers.quantum_learning_and_measurement
