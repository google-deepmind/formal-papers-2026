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

public import Papers.quantum_learning_and_measurement.OrderComplex

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Realizing the Fisher information of a certified velocity
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


open Metrology
variable {n : Type} [Fintype n] [DecidableEq n] {F K S T X D : Mat n}

/-- An eigenbasis of the score operator on the laboratory output attains
the bound when the input velocity is self-adjoint in the tested metric. -/
theorem lab_hermitian (hf : F = Sᴴ * S) (ht : S * T = 1) (h : (F * K).IsHermitian) :
    (S*K*T).IsHermitian := by
  have hx : Tᴴ * (F*K) * T = S*K*T := by
    rw [hf, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul, ht,
      conjTranspose_one, one_mul]
  rw [← hx]
  unfold Matrix.IsHermitian
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose, h.eq]
  simp only [Matrix.mul_assoc]

theorem score_basis (hF : F.PosDef) (hK : (F * K).IsHermitian) (U : Mat n) :
    ∃ (Y : Mat n) (d : n → ℝ), Yᴴ * Y = F ∧
      Y * (K * U) = diagonal (fun i => (d i : ℂ)) * (Y * U) := by
  obtain ⟨S,T,hs,ht,ht'⟩ := invertible_factor hF
  obtain ⟨Q,d,_,hq,he⟩ := real_spectrum (lab_hermitian hs ht' hK)
  refine ⟨Qᴴ*S,d,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc Q,hq,one_mul,hs]
  · rw [← he,Matrix.mul_assoc (Qᴴ * (S*K*T)) Q,
      Matrix.mul_assoc Qᴴ S U, ← Matrix.mul_assoc Q, hq, one_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T, ht, one_mul]

omit [DecidableEq n] in
theorem attainable (hX : X.PosDef) (hF : F.PosDef) (hK : (F * K).IsHermitian)
    (hd : D = K * X + X * Kᴴ) :
    ∃ H : n → Mat n, (∀ i, (H i).PosSemidef) ∧ (∑ i, H i) = F ∧
      oneFisher H X D = 4 * rp F (K*X*Kᴴ) := by
  classical
  obtain ⟨S,_,hs,_,_⟩ := invertible_factor hX
  have hx : X = Sᴴ * Sᴴᴴ := by rw [conjTranspose_conjTranspose,hs]
  have hh : D = K*Sᴴ*Sᴴᴴ + Sᴴ*(K*Sᴴ)ᴴ := by
    rw [hd,hx,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  obtain ⟨Y,d,hy,hw⟩ := score_basis hF hK Sᴴ
  have he := (rowEffect_sum Y).trans hy
  refine ⟨rowEffect Y, rowEffect_psd _, he, ?_⟩
  have hg : K*X*Kᴴ = K*Sᴴ*(K*Sᴴ)ᴴ := by
    rw [hx,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [oneFisher,hg,← he,rp_comm,rp_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rp_comm (K*Sᴴ*(K*Sᴴ)ᴴ)]
  exact row_saturation hx hh hw i

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
