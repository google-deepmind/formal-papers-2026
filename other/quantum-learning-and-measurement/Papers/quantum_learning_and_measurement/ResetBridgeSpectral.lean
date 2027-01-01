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

public import Papers.quantum_learning_and_measurement.ResetBridgeBlock
public import Papers.quantum_learning_and_measurement.FisherDesign

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Realizing the bounded report program on a possibly singular tester

A commuting generalized inverse gives a contraction on the support
of the total tester.  Its spectral report has the prescribed first
moment and no larger second moment.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

variable {n : Type} [Fintype n] [DecidableEq n]
variable {F S K Y L : Mat n}

omit [DecidableEq n] in
lemma commuting_inverse (hs : S.IsHermitian) :
    ∃ G : Mat n, G.IsHermitian ∧ S*G = G*S ∧ S*G*S = S := by
  classical
  obtain ⟨Q,d,h₁,h₂,he⟩ := real_spectrum hs
  let B := diagonal (fun i => (d i : ℂ)⁻¹)
  have hB : Bᴴ = B := by
    rw [show B = diagonal (fun i => (d i : ℂ)⁻¹) from rfl,diagonal_conjTranspose]
    congr 1
    funext i
    simp
  refine ⟨Q * B * Qᴴ,?_,conj_injective h₂ ?_,conj_injective h₂ ?_⟩
  · rw [Matrix.IsHermitian,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,hB,Matrix.mul_assoc]
  · rw [← conj_product h₂ S,← conj_product h₂ _ S,lift_diag h₁,he]
    unfold B
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  · rw [← conj_product h₂,← conj_product h₂,lift_diag h₁,he]
    unfold B
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_inv_mul_cancel _

omit [Fintype n] [DecidableEq n] in
lemma moment_swap (h : (fromBlocks F K K Y).PosSemidef) :
    K.IsHermitian ∧ (fromBlocks Y K Kᴴ F).PosSemidef := by
  have hk : K.IsHermitian := (psd_corner_adj h).symm
  refine ⟨hk,?_⟩
  rw [hk.eq]
  convert h.submatrix Sum.swap using 1
  ext (i|i) (j|j) <;> rfl

lemma support_contraction (h : (fromBlocks F K K Y).PosSemidef)
    (h₁ : (F + K).PosSemidef) (h₂ : (F - K).PosSemidef) :
    ∃ L : Mat n, L.IsHermitian ∧ (1+L).PosSemidef ∧ (1-L).PosSemidef ∧
      K = CFC.sqrt F * L * CFC.sqrt F ∧
      (Y - CFC.sqrt F * (L*L) * CFC.sqrt F).PosSemidef := by
  let S := CFC.sqrt F
  have hs : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg F)).isHermitian
  have hf : S*S = F := CFC.sqrt_mul_sqrt_self _ (psd_corner_left h).nonneg
  obtain ⟨G,hg,hc,hg'⟩ := commuting_inverse hs
  obtain ⟨hk,hp⟩ := moment_swap h
  obtain ⟨A,ha,hy⟩ := supported_schur hp
  let L := G*K*G
  have hl : L.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [L,conjTranspose_mul,hg.eq,hk.eq,Matrix.mul_assoc]
  have hsl : S*L = A*S := by
    have hkg : K*G = A*S := by
      rw [← ha, ← hf, Matrix.mul_assoc, Matrix.mul_assoc, hc, ← Matrix.mul_assoc S, hg']
    have ht : K*G*S = K := by rw [hkg, Matrix.mul_assoc,hf,ha]
    have hl' : S*G*K = K := by
      have hi := congrArg Matrix.conjTranspose ht
      rwa [conjTranspose_mul,conjTranspose_mul,hs.eq,hg.eq,hk.eq,← Matrix.mul_assoc] at hi
    unfold L
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hl',hkg]
  have hls : L*S = S*Aᴴ := by
    have hi := congrArg Matrix.conjTranspose hsl
    rwa [conjTranspose_mul S L,conjTranspose_mul A S,hs.eq,hl.eq] at hi
  have hps : (1-G*F*G).PosSemidef := by
    have ht := posSemidef_conjTranspose_mul_self (1-S*G)
    rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,hg.eq,hs.eq,
      ← hc,sub_mul,one_mul,mul_sub,mul_one,
      ← Matrix.mul_assoc (S*G),hg',sub_self,sub_zero] at ht
    rw [← hf,← Matrix.mul_assoc G,← hc,hg']
    exact ht
  refine ⟨L,hl,?_,?_,?_,?_⟩
  · have ht := hps.add (h₁.conjTranspose_mul_mul_same G)
    rwa [hg.eq,mul_add,add_mul,← add_assoc,sub_add_cancel] at ht
  · have ht := hps.add (h₂.conjTranspose_mul_mul_same G)
    rw [hg.eq,mul_sub,sub_mul] at ht
    convert ht using 1
    unfold L
    abel
  · change K = S*L*S
    rw [hsl,Matrix.mul_assoc,hf,ha]
  · change (Y-S*(L*L)*S).PosSemidef
    rw [← Matrix.mul_assoc, hsl,Matrix.mul_assoc (A*S),hls,← Matrix.mul_assoc,
      Matrix.mul_assoc A S S,hf]
    exact hy

lemma row_moment (S : Mat n) (f : n → ℝ) :
    ∑ i, f i • rowEffect S i = Sᴴ * diagonal (fun i => (f i : ℂ)) * S := by
  have hd : ∑ i, f i • (single i i 1 : Mat n) = diagonal (fun i => (f i : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.sum_apply,Matrix.single_apply]
    · rw [Matrix.diagonal_apply, ite_eq_right h, Matrix.sum_apply]
      apply Finset.sum_eq_zero
      intro k _
      rw [smul_single, Matrix.single_apply]
      exact ite_eq_right (fun e => h (e.1.symm.trans e.2))
  rw [← hd,Matrix.mul_sum,Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, rowEffect]

theorem contraction_report (S : Mat n) (hl : L.IsHermitian)
    (h₁ : (1 + L).PosSemidef) (h₂ : (1 - L).PosSemidef) :
    ∃ (H : n → Mat n) (f : n → ℝ), (∀ i, (H i).PosSemidef) ∧ (∀ i, |f i| ≤ 1) ∧
      (∑ i, H i) = Sᴴ*S ∧ (∑ i, f i • H i) = Sᴴ*L*S ∧
      (∑ i, (f i)^2 • H i) = Sᴴ*(L*L)*S := by
  obtain ⟨Q,f,hq,hq',he⟩ := real_spectrum hl
  have ht (A : Mat n) : (Qᴴ*S)ᴴ * (Qᴴ*A*Q) * (Qᴴ*S) = Sᴴ*A*S := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc Sᴴ Q,← Matrix.mul_assoc _ Qᴴ S,
      Matrix.mul_assoc Sᴴ _ Qᴴ,restore hq']
  refine ⟨rowEffect (Qᴴ*S),f,rowEffect_psd _,?_,?_,?_,?_⟩
  · intro i
    have ha := (h₁.conjTranspose_mul_mul_same Q).diag_nonneg (i := i)
    have hb := (h₂.conjTranspose_mul_mul_same Q).diag_nonneg (i := i)
    rw [mul_add,add_mul,mul_one,hq,he,Matrix.add_apply,one_apply_eq,diagonal_apply_eq,
      Complex.nonneg_iff,Complex.add_re,Complex.one_re,Complex.ofReal_re] at ha
    rw [mul_sub,sub_mul,mul_one,hq,he,Matrix.sub_apply,one_apply_eq,diagonal_apply_eq,
      Complex.nonneg_iff,Complex.sub_re,Complex.one_re,Complex.ofReal_re] at hb
    exact abs_le.mpr ⟨by linarith [ha.1],by linarith [hb.1]⟩
  · rw [rowEffect_sum,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc Q,hq',one_mul]
  · rw [row_moment,← he,ht]
  · have he' : Qᴴ * (L*L) * Q = diagonal (fun i => ((f i ^ 2 : ℝ) : ℂ)) := by
      rw [← conj_product hq',he,diagonal_mul_diagonal]
      simp only [Complex.ofReal_mul,sq]
    rw [row_moment,← he',ht]

omit [DecidableEq n] in
theorem spectral_report (h : (fromBlocks F K K Y).PosSemidef)
    (h₁ : (F + K).PosSemidef) (h₂ : (F - K).PosSemidef) :
    ∃ (H : n → Mat n) (f : n → ℝ), (∀ i, (H i).PosSemidef) ∧ (∀ i, |f i| ≤ 1) ∧
      (∑ i, H i) = F ∧ (∑ i, f i • H i) = K ∧ (Y - ∑ i, (f i)^2 • H i).PosSemidef := by
  classical
  obtain ⟨L,hl,ha,hb,hk,hy⟩ := support_contraction h h₁ h₂
  obtain ⟨H,f,hH,hf,hs,he,hm⟩ := contraction_report (CFC.sqrt F) hl ha hb
  have hr := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg F)).isHermitian.eq
  rw [hr,CFC.sqrt_mul_sqrt_self _ (psd_corner_left h).nonneg] at hs
  rw [hr,← hk] at he
  rw [hr] at hm
  exact ⟨H,f,hH,hf,hs,he,by rwa [hm]⟩

end QuantumLearning.Reset


end

end Papers.quantum_learning_and_measurement
