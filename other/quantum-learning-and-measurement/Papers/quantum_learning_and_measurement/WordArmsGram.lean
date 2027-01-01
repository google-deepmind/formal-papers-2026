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

public import Papers.quantum_learning_and_measurement.FisherChange

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A positive transport between possibly singular Gram matrices

Only a one-sided support inclusion is required. A spectral generalized
inverse is used on the support, with zero on the kernel. The resulting
transport is positive semidefinite. In the application, any zero
eigenvalue can occur only on a column carrying no nominal mass.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordArms

variable {k : Type} [Fintype k] [DecidableEq k] {P Q C : Mat k} {c : ℝ}

omit [DecidableEq k] in
private theorem root_nonneg (P : Mat k) :
    let _ : DecidableEq k := Classical.decEq k
    (CFC.sqrt P).PosSemidef := by
  classical
  exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

omit [DecidableEq k] in
private theorem root_kernel (hp : P.IsHermitian) (h : P * P * C = 0) : P*C = 0 := by
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [conjTranspose_mul, hp.eq, ← Matrix.mul_assoc, Matrix.mul_assoc Cᴴ,
    Matrix.mul_assoc, h, Matrix.mul_zero]

omit [DecidableEq k] in
/-- A positive matrix dominated by a multiple of P vanishes on ker(P). -/
theorem dominated_kernel (hq : Q.PosSemidef) (hc : 0 < c)
    (h : (P - c • Q).PosSemidef) (hz : P * C = 0) : Q*C = 0 := by
  classical
  have hu := (h.conjTranspose_mul_mul_same C).nonneg
  rw [Matrix.mul_assoc, Matrix.sub_mul, hz, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.mul_zero, Matrix.mul_smul, sub_nonneg] at hu
  have hv := ((hq.conjTranspose_mul_mul_same C).smul hc.le).nonneg
  rw [Matrix.mul_assoc] at hv
  have he := (smul_eq_zero.mp (le_antisymm hu hv)).resolve_left hc.ne'
  let R := CFC.sqrt Q
  have hr : R*R = Q := CFC.sqrt_mul_sqrt_self _ hq.nonneg
  have h0 : R*C = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul, (root_nonneg Q).isHermitian.eq, ← Matrix.mul_assoc,
      Matrix.mul_assoc Cᴴ, hr, Matrix.mul_assoc, he]
  rw [← hr, Matrix.mul_assoc, h0, Matrix.mul_zero]

omit [DecidableEq k] in
private theorem support_inverse (hp : P.PosSemidef) :
    ∃ S : Mat k, S.IsHermitian ∧ S*P = P*S ∧ P*S*P = P := by
  classical
  obtain ⟨U,f,_,rfl⟩ := basisOp_diagonal hp
  refine ⟨basisOp U (fun i => (f i)⁻¹), basisOp_adj _ _, ?_, ?_⟩
  · rw [basisOp_mul, basisOp_mul]
    congr 1
    funext i
    exact mul_comm _ _
  · rw [basisOp_mul, basisOp_mul]
    congr 1
    funext i
    exact mul_inv_mul_cancel _

omit [DecidableEq k] in
private theorem flip_identity {R S : Mat k} (hr : R.IsHermitian) (hs : S.IsHermitian)
    (h : R * S = R) : S*R = R := by
  have h' := congrArg Matrix.conjTranspose h
  rwa [conjTranspose_mul, hs.eq, hr.eq] at h'

omit [DecidableEq k] in
/-- The singular geometric-mean construction, with no rank assumptions. -/
theorem positive_transport (hp : P.PosSemidef) (hq : Q.PosSemidef) (hc : 0 < c)
    (h : (P - c • Q).PosSemidef) :
    ∃ T : Mat k, T.PosSemidef ∧ T*P*T = Q := by
  classical
  let R := CFC.sqrt P
  have hr : R.PosSemidef := root_nonneg _
  have hr2 : R*R = P := CFC.sqrt_mul_sqrt_self _ hp.nonneg
  obtain ⟨S,hs,hc',hi⟩ := support_inverse hr
  let E := S*R
  have he : E.IsHermitian := by
    rw [IsHermitian, show E = S*R from rfl, conjTranspose_mul, hr.isHermitian.eq, hs.eq, hc']
  have hre : R*E = R := by rw [show E = S*R from rfl, ← Matrix.mul_assoc, hi]
  have hpe : P*(E-1) = 0 := by
    rw [← hr2, Matrix.mul_assoc, Matrix.mul_sub, hre, Matrix.mul_one, sub_self, Matrix.mul_zero]
  have hqe := dominated_kernel hq hc h hpe
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hqe
  have heq := flip_identity hq.isHermitian he hqe
  let Y := CFC.sqrt (R*Q*R)
  have hy : Y.PosSemidef := root_nonneg _
  have hy2 : Y*Y = R*Q*R :=
    CFC.sqrt_mul_sqrt_self _ (by
      have h' := hq.mul_mul_conjTranspose_same R
      rw [hr.isHermitian.eq] at h'
      exact h'.nonneg)
  have hye : Y*E = Y := by
    have h' : Y*Y*(E-1) = 0 := by
      rw [hy2, Matrix.mul_assoc, Matrix.mul_sub, hre, Matrix.mul_one, sub_self, Matrix.mul_zero]
    simpa [Matrix.mul_sub, sub_eq_zero] using root_kernel hy.isHermitian h'
  have hey := flip_identity hy.isHermitian he hye
  have hpos := hy.mul_mul_conjTranspose_same S
  rw [hs.eq] at hpos
  refine ⟨S*Y*S,hpos,?_⟩
  calc
    _ = S*((Y*E)*(E*Y))*S := by
      rw [← hr2]
      dsimp only [E]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc R S, ← hc', Matrix.mul_assoc]
    _ = S*(R*Q*R)*S := by rw [hye, hey, hy2]
    _ = E*Q*E := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (S*R*Q),
        ← hc']
    _ = Q := by rw [heq, hqe]

variable {n : Type} [Fintype n] [DecidableEq n] {F G : Mat n} {V : Matrix n k ℂ}

omit [DecidableEq n] in
/-- Both output factors can be chosen square. After a common change
of column basis the second arm is the first times a nonnegative diagonal. -/
theorem proportional_factors (hf : F.PosSemidef) (hg : G.PosSemidef) (hc : 0 < c)
    (h : (F - c • G).PosSemidef) (V : Matrix n k ℂ) :
    ∃ (A B : Mat n) (U : unitaryGroup k ℂ) (t : k → ℝ),
      Aᴴ*A = F ∧ Bᴴ*B = G ∧ (∀ i, 0 ≤ t i) ∧
      B*(V*U.val) = A*(V*U.val) * diagonal (fun i => (t i : ℂ)) := by
  classical
  have h' := h.conjTranspose_mul_mul_same V
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] at h'
  obtain ⟨T,ht,he⟩ := positive_transport (hf.conjTranspose_mul_mul_same V)
    (hg.conjTranspose_mul_mul_same V) hc h'
  obtain ⟨X,hx⟩ := CombFactor.constant_square hf
  obtain ⟨Y,hy⟩ := CombFactor.constant_square hg
  have hgram : (Yᴴ*V)ᴴ*(Yᴴ*V) = (Xᴴ*V*T)ᴴ*(Xᴴ*V*T) := by
    have he' := he
    rw [← hx, ← hy] at he'
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, ht.isHermitian.eq,
      Matrix.mul_assoc] at he' ⊢
    exact he'.symm
  obtain ⟨L,hl,hl'⟩ := CombFactor.equal_gram_extension _ _ hgram
  obtain ⟨U,t,ht',hT⟩ := basisOp_diagonal ht
  refine ⟨Xᴴ,L*Yᴴ,U,t,by rw [conjTranspose_conjTranspose,hx],?_,ht',?_⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc Lᴴ, hl, Matrix.one_mul, hy]
  · have hu : U.valᴴ*U.val = 1 := Unitary.coe_star_mul_self U
    rw [← Matrix.mul_assoc, Matrix.mul_assoc L, hl', hT, basisOp, Matrix.mul_assoc,
      Matrix.mul_assoc U.val, Matrix.mul_assoc U.val, Matrix.mul_assoc (diagonal _),
      hu, Matrix.mul_one]
    simp only [Matrix.mul_assoc]

end QuantumLearning.WordArms

end

end Papers.quantum_learning_and_measurement
