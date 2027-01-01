module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "How Many Measurement Settings Can Quantum Nonlocality Require?",
Hexagon 2612.03323v1 (2026), https://hexagonmath.org/2612.03323v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/bell-setting-bound/tree/ab18fec137d1681a56a7152df98a306f79330061
-/

public import Papers.bell_setting_bound.StrengtheningWitness322

/-!
# StrengtheningWitnesses

Part of the Lean 4 formalization of `other/bell-setting-bound` (Hexagon `2612.03323v1`).
-/

namespace Papers.bell_setting_bound

@[expose] public section

namespace SharpBell

open scoped BigOperators ComplexOrder Matrix Kronecker

/-! ### Section 4: Exact-ℚ Cayley Two-Qutrit Witness for `(2, 3, 2)` (`d_min(2, 3, 2) ≤ 3`) -/

section Witness232

instance instNeZeroSettingBound23 : NeZero (settingBound 2 3) := ⟨by decide⟩

/-- Unnormalized full-Schmidt-rank real state matrix `Ψ ∈ ℚ^{3 × 3}` (Theorem 18(2)). -/
noncomputable def psiMat232 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(-1 : ℝ) / 4, -3 / 8, 3 / 8;
     2 / 7, 3 / 8, 0;
     3 / 5, -1 / 5, -1 / 8]

/-- Exact Frobenius norm squared `‖Ψ‖_F^2 = 481 / 490`. -/
noncomputable def nrm2Of232 : ℝ := 481 / 490

lemma frobenius_psiMat232 :
    ∑ i : Fin 3, ∑ j : Fin 3, (psiMat232 i j) ^ 2 = nrm2Of232 := by
  simp only [Fin.sum_univ_three, psiMat232, nrm2Of232, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- **Theorem 18(2) — Full Schmidt rank `3`:** `det(Ψ) = -963 / 8960 ≠ 0`. -/
theorem det_psiMat232 : psiMat232.det = -(963 : ℝ) / 8960 := by
  rw [Matrix.det_fin_three]
  simp only [psiMat232, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  norm_num

lemma det_psiMat232_ne_zero : psiMat232.det ≠ 0 := by
  rw [det_psiMat232]; norm_num

/-- Unnormalized pure two-qutrit state vector `|Ψ̃⟩ ∈ ℂ^3 ⊗ ℂ^3`. -/
noncomputable def v232 : Fin 3 × Fin 3 → ℂ := fun p => (psiMat232 p.1 p.2 : ℂ)

/-- Pure two-qutrit density matrix `ρ_232 = (‖Ψ‖_F^2)⁻¹ |Ψ̃⟩⟨Ψ̃|`. -/
noncomputable def rho232 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  ((nrm2Of232⁻¹ : ℝ) : ℂ) • Matrix.vecMulVec v232 (star v232)

lemma isDensityMatrix_rho232 : IsDensityMatrix rho232 := by
  have hn_pos : 0 < nrm2Of232 := by unfold nrm2Of232; norm_num
  refine ⟨posSemidef_smul_vecMulVec (inv_nonneg.mpr (le_of_lt hn_pos)) v232, ?_⟩
  rw [rho232, Matrix.trace_smul, smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag,
    Matrix.vecMulVec_apply, Pi.star_apply, v232, Complex.star_def, Complex.conj_ofReal]
  rw [Fintype.sum_prod_type]
  have hsq : (∑ i : Fin 3, ∑ j : Fin 3, (psiMat232 i j : ℂ) * (psiMat232 i j : ℂ)) =
      (nrm2Of232 : ℂ) := by
    have h1 : ∀ i j : Fin 3, (psiMat232 i j : ℂ) *
      (psiMat232 i j : ℂ) = (((psiMat232 i j) ^ 2 : ℝ) : ℂ) :=
      fun i j => by push_cast; ring
    simp_rw [h1, ← Complex.ofReal_sum, frobenius_psiMat232]
  rw [hsq, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hn_pos), Complex.ofReal_one]

lemma isPure_rho232 : rho232 * rho232 = rho232 := by
  have hn_pos : 0 < nrm2Of232 := by unfold nrm2Of232; norm_num
  ext p q
  simp only [rho232, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    smul_eq_mul]
  have hnorm : (∑ r : Fin 3 × Fin 3, star (v232 r) * v232 r) = (nrm2Of232 : ℂ) := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ i j : Fin 3, star (v232 (i, j)) * v232 (i, j) = (((psiMat232 i j) ^ 2 : ℝ) : ℂ) :=
      fun i j => by simp only [v232, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    simp_rw [h1, ← Complex.ofReal_sum, frobenius_psiMat232]
  have hrew :
      (∑ r : Fin 3 × Fin 3,
        ((nrm2Of232⁻¹ : ℝ) : ℂ) * (v232 p * star (v232 r)) *
          (((nrm2Of232⁻¹ : ℝ) : ℂ) * (v232 r * star (v232 q)))) =
      ((nrm2Of232⁻¹ : ℝ) : ℂ) * (v232 p * star (v232 q)) *
        (((nrm2Of232⁻¹ : ℝ) : ℂ) * ∑ r : Fin 3 × Fin 3, star (v232 r) * v232 r) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hrew, hnorm, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hn_pos),
      Complex.ofReal_one, mul_one]

/-- Real rank-1 outer product `u uᵀ` as a `3 × 3` complex matrix. -/
def rank1Proj3 (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.vecMulVec (fun i => (u i : ℂ)) (star fun i => (u i : ℂ))

lemma posSemidef_rank1Proj3 (u : Fin 3 → ℝ) : (rank1Proj3 u).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star (fun i => (u i : ℂ))

lemma isHermitian_rank1Proj3 (u : Fin 3 → ℝ) : (rank1Proj3 u).IsHermitian :=
  (posSemidef_rank1Proj3 u).isHermitian

lemma isProj_rank1Proj3 {u : Fin 3 → ℝ} (hu : ∑ i : Fin 3, (u i) ^ 2 = 1) :
    rank1Proj3 u * rank1Proj3 u = rank1Proj3 u := by
  ext i j
  simp only [rank1Proj3, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Complex.star_def, Complex.conj_ofReal]
  have hrew : (∑ k : Fin 3, (u i : ℂ) * (u k : ℂ) * ((u k : ℂ) * (u j : ℂ))) =
      (u i : ℂ) * (u j : ℂ) * ∑ k : Fin 3, (((u k) ^ 2 : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  rw [hrew, ← Complex.ofReal_sum, hu, Complex.ofReal_one, mul_one]

/-- Complementary projector `I_3 - u uᵀ` is PSD, Hermitian, and idempotent whenever `‖u‖^2 = 1`
(proved via `Q = Qᴴ * Q` and `Matrix.posSemidef_conjTranspose_mul_self`, zero eigenvalues!). -/
lemma isPOVM_compl_rank1Proj3 {u : Fin 3 → ℝ} (hu : ∑ i : Fin 3, (u i) ^ 2 = 1) :
    IsPOVM ![1 - rank1Proj3 u, rank1Proj3 u] := by
  have hP2 : rank1Proj3 u * rank1Proj3 u = rank1Proj3 u := isProj_rank1Proj3 hu
  have hPh : (rank1Proj3 u)ᴴ = rank1Proj3 u := isHermitian_rank1Proj3 u
  have hQ_eq : (1 - rank1Proj3 u) = (1 - rank1Proj3 u)ᴴ * (1 - rank1Proj3 u) := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh,
        sub_mul, mul_sub, one_mul, mul_one, hP2]
    abel
  refine ⟨Fin.forall_fin_two.mpr ⟨?_, posSemidef_rank1Proj3 u⟩, ?_⟩
  · rw [hQ_eq]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - rank1Proj3 u)
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_add_cancel]

/-- Exact rational Cayley orthogonal matrices `U_0, U_1 ∈ SO(3, ℚ)` (Theorem 18(2)). -/
noncomputable def skew0Of232 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, (-1 : ℝ) / 2, 3 / 7;
     1 / 2, 0, 9 / 8;
     -3 / 7, -9 / 8, 0]

/-- Auxiliary definition `skew1Of232` in `StrengtheningWitnesses`. -/
noncomputable def skew1Of232 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, (4 : ℝ) / 7, 10 / 7;
     -4 / 7, 0, 6 / 5;
     -10 / 7, -6 / 5, 0]

/-- Auxiliary definition `u0Of232` in `StrengtheningWitnesses`. -/
noncomputable def u0Of232 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(1149 : ℝ) / 1693, 112 / 8465, -6216 / 8465;
     -1232 / 1693, -1041 / 8465, -5712 / 8465;
     -168 / 1693, 1680 / 1693, -125 / 1693]

/-- Auxiliary definition `u1Of232` in `StrengtheningWitnesses`. -/
noncomputable def u1Of232 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(89 : ℝ) / 5889, -5600 / 5889, -140 / 453;
     -2800 / 5889, 1561 / 5889, -380 / 453;
     5180 / 5889, 940 / 5889, -203 / 453]

private lemma forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by
  intro i
  have hlt := i.isLt
  by_cases hi0 : i.val = 0
  · exact (Fin.ext hi0 : i = 0) ▸ h0
  · by_cases hi1 : i.val = 1
    · exact (Fin.ext hi1 : i = 1) ▸ h1
    · exact (Fin.ext (by omega) : i = 2) ▸ h2

private lemma forall_fin_five {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ i : Fin 5, P i := by
  intro i
  have hlt := i.isLt
  by_cases hi0 : i.val = 0
  · exact (Fin.ext hi0 : i = 0) ▸ h0
  · by_cases hi1 : i.val = 1
    · exact (Fin.ext hi1 : i = 1) ▸ h1
    · by_cases hi2 : i.val = 2
      · exact (Fin.ext hi2 : i = 2) ▸ h2
      · by_cases hi3 : i.val = 3
        · exact (Fin.ext hi3 : i = 3) ▸ h3
        · exact (Fin.ext (by omega) : i = 4) ▸ h4

lemma cayley_eq_U0 : (1 + skew0Of232) * u0Of232 = 1 - skew0Of232 := by
  ext i j; revert i j
  refine forall_fin_three ?_ ?_ ?_ <;> refine forall_fin_three ?_ ?_ ?_ <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
      skew0Of232, u0Of232, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num

lemma cayley_eq_U1 : (1 + skew1Of232) * u1Of232 = 1 - skew1Of232 := by
  ext i j; revert i j
  refine forall_fin_three ?_ ?_ ?_ <;> refine forall_fin_three ?_ ?_ ?_ <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
      skew1Of232, u1Of232, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num

lemma orth_U0_mul_transpose : u0Of232 * u0Of232ᵀ = 1 := by
  ext i j; revert i j
  refine forall_fin_three ?_ ?_ ?_ <;> refine forall_fin_three ?_ ?_ ?_ <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
      u0Of232, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num

lemma orth_U0_transpose_mul : u0Of232ᵀ * u0Of232 = 1 := by
  ext i j; revert i j
  refine forall_fin_three ?_ ?_ ?_ <;> refine forall_fin_three ?_ ?_ ?_ <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
      u0Of232, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num

lemma orth_U1_mul_transpose : u1Of232 * u1Of232ᵀ = 1 := by
  ext i j; revert i j
  refine forall_fin_three ?_ ?_ ?_ <;> refine forall_fin_three ?_ ?_ ?_ <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
      u1Of232, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num

lemma orth_U1_transpose_mul : u1Of232ᵀ * u1Of232 = 1 := by
  ext i j; revert i j
  refine forall_fin_three ?_ ?_ ?_ <;> refine forall_fin_three ?_ ?_ ?_ <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
      u1Of232, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num

/-- Alice's two 3-outcome rank-1 projective measurements on `ℂ^3` from columns of `U_0, U_1`. -/
noncomputable def alice232 : Fin 2 → Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![fun a => rank1Proj3 (fun i => u0Of232 i a),
    fun a => rank1Proj3 (fun i => u1Of232 i a)]

lemma isPOVM_from_orth3 {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U * Uᵀ = 1) :
    IsPOVM (fun a : Fin 3 => rank1Proj3 (fun i => U i a)) := by
  refine ⟨fun a => posSemidef_rank1Proj3 _, ?_⟩
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hU
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij
  simp only [Matrix.sum_apply, rank1Proj3, Matrix.vecMulVec_apply, Pi.star_apply,
    Complex.star_def, Complex.conj_ofReal, Matrix.one_apply, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, hij]
  split_ifs <;> simp

lemma isPOVM_alice232 (x : Fin 2) : IsPOVM (alice232 x) := by
  revert x
  exact Fin.forall_fin_two.mpr
    ⟨isPOVM_from_orth3 orth_U0_mul_transpose, isPOVM_from_orth3 orth_U1_mul_transpose⟩

/-- Bob's five exact rational stereographic unit vectors `b_0, ..., b_4 ∈ S^2 ∩ ℚ^3`. -/
noncomputable def bVec232 : Fin 5 → Fin 3 → ℝ :=
  ![![(-128 : ℝ) / 137, 48 / 137, -9 / 137],
    ![(8624 : ℝ) / 10089, -3584 / 10089, -3817 / 10089],
    ![(-16128 : ℝ) / 25097, 3920 / 25097, -18825 / 25097],
    ![(-8 : ℝ) / 33, 8 / 33, 31 / 33],
    ![(0 : ℝ), 40 / 41, 9 / 41]]

lemma bVec232_0 : bVec232 0 = ![(-128 : ℝ) / 137, 48 / 137, -9 / 137] := rfl
lemma bVec232_1 : bVec232 1 = ![(8624 : ℝ) / 10089, -3584 / 10089, -3817 / 10089] := rfl
lemma bVec232_2 : bVec232 2 = ![(-16128 : ℝ) / 25097, 3920 / 25097, -18825 / 25097] := rfl
lemma bVec232_3 : bVec232 3 = ![(-8 : ℝ) / 33, 8 / 33, 31 / 33] := rfl
lemma bVec232_4 : bVec232 4 = ![(0 : ℝ), 40 / 41, 9 / 41] := rfl

lemma bVec232_unit (k : Fin 5) : ∑ i : Fin 3, (bVec232 k i) ^ 2 = 1 := by
  revert k
  refine forall_fin_five ?_ ?_ ?_ ?_ ?_ <;>
  · simp only [Fin.sum_univ_three, bVec232_0, bVec232_1, bVec232_2, bVec232_3, bVec232_4,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num

/-- Auxiliary definition `bob232` in `StrengtheningWitnesses`. -/
noncomputable def bob232 : Fin (settingBound 2 3) → Fin 2 → Matrix (Fin 3) (Fin 3) ℂ := fun y =>
  match (equivTwo 3 (by omega)).symm y with
  | Sum.inl (i, j) =>
      let v : Fin 3 → ℝ :=
        if i.val.val = 1 then
          if j.val.val = 1 then bVec232 0 else bVec232 1
        else
          if j.val.val = 1 then bVec232 2 else bVec232 3
      ![1 - rank1Proj3 v, rank1Proj3 v]
  | Sum.inr () => ![1 - rank1Proj3 (bVec232 4), rank1Proj3 (bVec232 4)]

/-- Auxiliary definition `p232` in `StrengtheningWitnesses`. -/
noncomputable def p232 : Behavior 2 3 (settingBound 2 3) 2 := fun a b x y =>
  ((rho232 * (alice232 x a ⊗ₖ bob232 y b)).trace).re

/-- Exact rank-1 bilinear Born-rule trace formula on `rho232`:
`Tr[ρ_232 (u uᵀ ⊗ v vᵀ)] = (481/490)⁻¹ * (uᵀ Ψ v)^2`. -/
lemma trace_rho232_rank1_rank1 (u v : Fin 3 → ℝ) :
    (rho232 * (rank1Proj3 u ⊗ₖ rank1Proj3 v)).trace =
      ((nrm2Of232⁻¹ * (∑ i : Fin 3, ∑ j : Fin 3, u i * psiMat232 i j * v j) ^ 2 : ℝ) : ℂ) := by
  rw [rho232, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply, rank1Proj3, v232,
    Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hreal :
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        (psiMat232 i j : ℂ) * (psiMat232 k l : ℂ) *
          ((u k : ℂ) * (u i : ℂ) * ((v l : ℂ) * (v j : ℂ)))) =
      (((∑ i : Fin 3, ∑ j : Fin 3, u i * psiMat232 i j * v j) ^ 2 : ℝ) : ℂ) := by
    have hsq :
        (∑ i : Fin 3, ∑ j : Fin 3, u i * psiMat232 i j * v j) ^ 2 =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          psiMat232 i j * psiMat232 k l * (u k * u i * (v l * v j)) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [hsq]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hreal, ← Complex.ofReal_mul]

lemma trace_rho232_rank1_one (u : Fin 3 → ℝ) :
    (rho232 * (rank1Proj3 u ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ))).trace =
      ((nrm2Of232⁻¹ * ∑ j : Fin 3, (∑ i : Fin 3, u i * psiMat232 i j) ^ 2 : ℝ) : ℂ) := by
  rw [rho232, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply, rank1Proj3, v232,
    Pi.star_apply, Complex.star_def, Complex.conj_ofReal, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hreal :
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        (psiMat232 i j : ℂ) * (psiMat232 k l : ℂ) *
          ((u k : ℂ) * (u i : ℂ) * (if l = j then (1 : ℂ) else 0))) =
      ((∑ j : Fin 3, (∑ i : Fin 3, u i * psiMat232 i j) ^ 2 : ℝ) : ℂ) := by
    have hinner : ∀ i j k : Fin 3,
        (∑ l : Fin 3, (psiMat232 i j : ℂ) * (psiMat232 k l : ℂ) *
          ((u k : ℂ) * (u i : ℂ) * (if l = j then (1 : ℂ) else 0))) =
        (((u i * psiMat232 i j) * (u k * psiMat232 k j) : ℝ) : ℂ) := by
      intro i j k
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, mul_one]; push_cast; ring
      · intro l _ hl; simp [hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [Finset.sum_comm]
    have hsq : ∀ j : Fin 3,
        (∑ i : Fin 3, ∑ k : Fin 3, (((u i * psiMat232 i j) * (u k * psiMat232 k j) : ℝ) : ℂ)) =
        (((∑ i : Fin 3, u i * psiMat232 i j) ^ 2 : ℝ) : ℂ) := fun j => by
      simp_rw [← Complex.ofReal_sum]
      congr 1
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    simp_rw [hsq, ← Complex.ofReal_sum]
  rw [hreal, ← Complex.ofReal_mul]

lemma trace_rho232_one_rank1 (v : Fin 3 → ℝ) :
    (rho232 * ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ rank1Proj3 v)).trace =
      ((nrm2Of232⁻¹ * ∑ i : Fin 3, (∑ j : Fin 3, psiMat232 i j * v j) ^ 2 : ℝ) : ℂ) := by
  rw [rho232, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply, rank1Proj3, v232,
    Pi.star_apply, Complex.star_def, Complex.conj_ofReal, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hreal :
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        (psiMat232 i j : ℂ) * (psiMat232 k l : ℂ) *
          ((if k = i then (1 : ℂ) else 0) * ((v l : ℂ) * (v j : ℂ)))) =
      ((∑ i : Fin 3, (∑ j : Fin 3, psiMat232 i j * v j) ^ 2 : ℝ) : ℂ) := by
    have hinner : ∀ i j : Fin 3,
        (∑ k : Fin 3, ∑ l : Fin 3, (psiMat232 i j : ℂ) * (psiMat232 k l : ℂ) *
          ((if k = i then (1 : ℂ) else 0) * ((v l : ℂ) * (v j : ℂ)))) =
        ∑ l : Fin 3, (((psiMat232 i j * v j) * (psiMat232 i l * v l) : ℝ) : ℂ) := by
      intro i j
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun l _ => by simp only [↓reduceIte, one_mul]; push_cast; ring
      · intro k _ hk; exact Finset.sum_eq_zero fun l _ => by simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    have hsq : ∀ i : Fin 3,
        (∑ j : Fin 3, ∑ l : Fin 3, (((psiMat232 i j * v j) * (psiMat232 i l * v l) : ℝ) : ℂ)) =
        (((∑ j : Fin 3, psiMat232 i j * v j) ^ 2 : ℝ) : ℂ) := fun i => by
      simp_rw [← Complex.ofReal_sum]
      congr 1
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    simp_rw [hsq, ← Complex.ofReal_sum]
  rw [hreal, ← Complex.ofReal_mul]

lemma trace_rho232_rank1_compl (u v : Fin 3 → ℝ) :
    (rho232 * (rank1Proj3 u ⊗ₖ (1 - rank1Proj3 v))).trace =
      (((nrm2Of232⁻¹ * ∑ j : Fin 3, (∑ i : Fin 3, u i * psiMat232 i j) ^ 2) -
        (nrm2Of232⁻¹ * (∑ i : Fin 3, ∑ j : Fin 3, u i * psiMat232 i j * v j) ^ 2) : ℝ) : ℂ) := by
  have hsub : rank1Proj3 u ⊗ₖ ((1 : Matrix (Fin 3) (Fin 3) ℂ) - rank1Proj3 v) =
      (rank1Proj3 u ⊗ₖ 1) - (rank1Proj3 u ⊗ₖ rank1Proj3 v) := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp [Matrix.kroneckerMap_apply, mul_sub]
  rw [hsub, mul_sub, Matrix.trace_sub, trace_rho232_rank1_one, trace_rho232_rank1_rank1,
      Complex.ofReal_sub]

/-- **Theorem 18(2) — Quantum realizability in dimension `d = 3` (`d_min(2, 3, 2) ≤ 3`):** -/
theorem isQuantumDim_p232 : IsQuantumDim 3 3 p232 := by
  refine ⟨by omega, by omega, rho232, alice232, bob232, isDensityMatrix_rho232, isPOVM_alice232,
    ?_, ?_⟩
  · intro y; unfold bob232
    cases (equivTwo 3 (by omega)).symm y with
    | inl ij =>
      rcases ij with ⟨i, j⟩
      dsimp only
      split_ifs
      · exact isPOVM_compl_rank1Proj3 (bVec232_unit 0)
      · exact isPOVM_compl_rank1Proj3 (bVec232_unit 1)
      · exact isPOVM_compl_rank1Proj3 (bVec232_unit 2)
      · exact isPOVM_compl_rank1Proj3 (bVec232_unit 3)
    | inr u => cases u; exact isPOVM_compl_rank1Proj3 (bVec232_unit 4)
  · intro a b x y
    have hA : ∃ u : Fin 3 → ℝ, alice232 x a = rank1Proj3 u := by
      revert x; exact Fin.forall_fin_two.mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    have hB : ∃ v : Fin 3 → ℝ, bob232 y b = (if b = 0 then 1 - rank1Proj3 v else rank1Proj3 v) := by
      unfold bob232
      cases (equivTwo 3 (by omega)).symm y with
      | inl ij =>
        rcases ij with ⟨i, j⟩
        refine ⟨if i.val.val = 1 then (if j.val.val = 1 then bVec232 0 else bVec232 1)
                else (if j.val.val = 1 then bVec232 2 else bVec232 3), ?_⟩
        revert b; exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
      | inr u =>
        cases u; refine ⟨bVec232 4, ?_⟩
        revert b; exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
    rcases hA with ⟨u, hu⟩
    rcases hB with ⟨v, hv⟩
    have hreal : ∃ r : ℝ, (rho232 * (alice232 x a ⊗ₖ bob232 y b)).trace = (r : ℂ) := by
      rw [hu, hv]
      split_ifs
      · exact ⟨_, trace_rho232_rank1_compl u v⟩
      · exact ⟨_, trace_rho232_rank1_rank1 u v⟩
    rcases hreal with ⟨r, hr⟩
    simp [p232, hr]

private noncomputable abbrev e232 := equivTwo 3 (by omega)
private abbrev a1_232 : PosFin 3 := ⟨1, by decide⟩
private abbrev a2_232 : PosFin 3 := ⟨2, by decide⟩

private lemma sum_posFin3_val (f : Fin 3 → ℝ) : ∑ a : PosFin 3, f a.val = f 1 + f 2 := by
  have ha21 : a2_232 ≠ a1_232 := fun h => by
    have hv := congrArg (fun a : PosFin 3 => a.val.val) h
    simp at hv
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a1_232), Finset.sum_eq_single a2_232]
  · intro a ha hne2
    exfalso
    have hne1 : a ≠ a1_232 := Finset.ne_of_mem_erase ha
    have hlt := a.val.isLt
    have h0 : a.val.val ≠ 0 := fun hv => a.property (Fin.ext hv)
    have h1 : a.val.val ≠ 1 := fun hv => hne1 (Subtype.ext (Fin.ext hv))
    have h2 : a.val.val ≠ 2 := fun hv => hne2 (Subtype.ext (Fin.ext hv))
    omega
  · intro h; exfalso; exact h (Finset.mem_erase.mpr ⟨ha21, Finset.mem_univ _⟩)

private lemma sum_posFin3_self (f : PosFin 3 → ℝ) :
    ∑ i : PosFin 3, f i = f a1_232 + f a2_232 := by
  have ha21 : a2_232 ≠ a1_232 := fun h => by
    have hv := congrArg (fun a : PosFin 3 => a.val.val) h
    simp at hv
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a1_232), Finset.sum_eq_single a2_232]
  · intro i hi hne2
    exfalso
    have hne1 : i ≠ a1_232 := Finset.ne_of_mem_erase hi
    have hlt := i.val.isLt; have h0 : i.val.val ≠ 0 := fun hv => i.property (Fin.ext hv)
    have h1 : i.val.val ≠ 1 := fun hv => hne1 (Subtype.ext (Fin.ext hv))
    have h2 : i.val.val ≠ 2 := fun hv => hne2 (Subtype.ext (Fin.ext hv))
    omega
  · intro h; exfalso; exact h (Finset.mem_erase.mpr ⟨ha21, Finset.mem_univ _⟩)

private lemma sum_posFin2_self (f : PosFin 2 → ℝ) : ∑ b : PosFin 2, f b = f ⟨1, by decide⟩ := by
  let b1 : PosFin 2 := ⟨1, by decide⟩
  rw [Finset.sum_eq_single b1]
  · intro b _ hb
    exfalso; apply hb; apply Subtype.ext
    have hlt := b.val.isLt; have h0 : b.val.val ≠ 0 := fun hv => b.property (Fin.ext hv)
    exact Fin.ext (show b.val.val = 1 by omega)
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma p232_alice_marg (x : Fin 2) (a : Fin 3) (u : Fin 3 → ℝ)
    (hu : alice232 x a = rank1Proj3 u) :
    ∑ b : Fin 2, p232 a b x 0 =
      nrm2Of232⁻¹ * ∑ j : Fin 3, (∑ i : Fin 3, u i * psiMat232 i j) ^ 2 := by
  have hbob_sum : ∑ b : Fin 2, bob232 0 b = 1 := by
    unfold bob232
    cases (equivTwo 3 (by omega)).symm 0 with
    | inl ij =>
      rcases ij with ⟨i, j⟩; dsimp only; split_ifs
      · exact (isPOVM_compl_rank1Proj3 (bVec232_unit 0)).2
      · exact (isPOVM_compl_rank1Proj3 (bVec232_unit 1)).2
      · exact (isPOVM_compl_rank1Proj3 (bVec232_unit 2)).2
      · exact (isPOVM_compl_rank1Proj3 (bVec232_unit 3)).2
    | inr u => cases u; exact (isPOVM_compl_rank1Proj3 (bVec232_unit 4)).2
  unfold p232
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, ← kronecker_sum_right,
      hbob_sum, hu, trace_rho232_rank1_one, Complex.ofReal_re]

private lemma p232_joint_eq (x : Fin 2) (a : Fin 3) (s : SettingTwo 3) (u v : Fin 3 → ℝ)
    (hu : alice232 x a = rank1Proj3 u)
    (hv : bob232 (e232 s) 1 = rank1Proj3 v) :
    p232 a 1 x (e232 s) =
      nrm2Of232⁻¹ * (∑ i : Fin 3, ∑ j : Fin 3, u i * psiMat232 i j * v j) ^ 2 := by
  simp only [p232, hu, hv, trace_rho232_rank1_rank1, Complex.ofReal_re]

private lemma p232_eval_part1 :
    (∑ x : Fin 2, ∑ a : PosFin 3, (facetFamilyTwo 3 (by omega)).gx x a.val *
      ∑ b : Fin 2, p232 a.val b x 0) =
    -(14863739284793539 : ℝ) / 63750095227509132 := by
  rw [Fin.sum_univ_two]
  simp_rw [sum_posFin3_self]
  simp only [facetFamilyTwo, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Nat.cast_ofNat]
  simp_rw [ite_eq_left (by decide : (1 : Fin 3) ≠ 0), ite_eq_left (by decide : (2 : Fin 3) ≠ 0)]
  rw [p232_alice_marg 0 1 _ rfl, p232_alice_marg 0 2 _ rfl,
      p232_alice_marg 1 1 _ rfl, p232_alice_marg 1 2 _ rfl]
  simp only [Fin.sum_univ_three, nrm2Of232, psiMat232, u0Of232, u1Of232, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num

private lemma p232_eval_part2 :
    (∑ y : Fin (settingBound 2 3), (facetFamilyTwo 3 (by omega)).c y *
      ∑ a : Fin 3, ∑ b : PosFin 2, p232 a b.val 0 y) =
    -(nrm2Of232⁻¹ * ∑ i : Fin 3, (∑ j : Fin 3, psiMat232 i j * bVec232 4 j) ^ 2) := by
  have hpB1_star :
      ∑ a : Fin 3, p232 a 1 0 (e232 (Sum.inr ())) =
        nrm2Of232⁻¹ * ∑ i : Fin 3, (∑ j : Fin 3, psiMat232 i j * bVec232 4 j) ^ 2 := by
    unfold p232
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, ← kronecker_sum_left,
        (isPOVM_alice232 0).2]
    have hb : bob232 (e232 (Sum.inr ())) 1 = rank1Proj3 (bVec232 4) := by simp [bob232, e232]
    rw [hb, trace_rho232_one_rank1, Complex.ofReal_re]
  rw [← Equiv.sum_comp e232]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, show (default : Unit) = () from rfl]
  have hinl : (∑ ij : PosFin 3 × PosFin 3,
      (facetFamilyTwo 3 (by omega)).c (e232 (Sum.inl ij)) *
        ∑ a : Fin 3, ∑ b : PosFin 2, p232 a b.val 0 (e232 (Sum.inl ij))) = 0 :=
    Finset.sum_eq_zero fun _ _ => by simp [facetFamilyTwo, e232, cTwoRaw]
  rw [hinl, zero_add]
  simp only [facetFamilyTwo, e232, Equiv.symm_apply_apply, cTwoRaw]
  simp_rw [sum_posFin2_self]
  rw [hpB1_star]; ring

private lemma p232_eval_part3 :
    (∑ x : Fin 2, ∑ y : Fin (settingBound 2 3), ∑ a : PosFin 3, ∑ b : PosFin 2,
      (facetFamilyTwo 3 (by omega)).u y x a.val * p232 a.val b.val x y) =
    (-p232 1 1 0 (e232 (Sum.inl (a1_232, a1_232))) + p232 1 1 1 (e232 (Sum.inl (a1_232, a1_232))))
    + (-p232 1 1 0 (e232 (Sum.inl (a1_232, a2_232))) + p232 2 1 1 (e232 (Sum.inl (a1_232, a2_232))))
    + (-p232 2 1 0 (e232 (Sum.inl (a2_232, a1_232))) + p232 1 1 1 (e232 (Sum.inl (a2_232, a1_232))))
    + (-p232 2 1 0 (e232 (Sum.inl (a2_232, a2_232))) + p232 2 1 1 (e232 (Sum.inl (a2_232, a2_232))))
    + (p232 1 1 0 (e232 (Sum.inr ())) + p232 2 1 0 (e232 (Sum.inr ())) +
       p232 1 1 1 (e232 (Sum.inr ())) + p232 2 1 1 (e232 (Sum.inr ()))) := by
  rw [Finset.sum_comm, ← Equiv.sum_comp e232]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
    show (default : Unit) = () from rfl]
  simp_rw [sum_posFin3_self, Fin.sum_univ_two, sum_posFin2_self]
  simp only [facetFamilyTwo, e232, Equiv.symm_apply_apply, uTwoRaw, a1_232, a2_232,
    show (1 : Fin 2) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
  rw [ite_eq_left (by decide : (1 : Fin 3) ≠ 0), ite_eq_left (by decide : (2 : Fin 3) ≠ 0)]
  ring

private lemma p232_cell_11 :
    -p232 1 1 0 (e232 (Sum.inl (a1_232, a1_232))) + p232 1 1 1 (e232 (Sum.inl (a1_232, a1_232))) =
    -(578253281989370903635 : ℝ) / 1794788305987678347762 := by
  have hB11 : bob232 (e232 (Sum.inl (a1_232, a1_232))) 1 = rank1Proj3 (bVec232 0) := by
    simp [bob232, e232, a1_232]
  rw [p232_joint_eq 0 1 _ _ _ rfl hB11, p232_joint_eq 1 1 _ _ _ rfl hB11]
  simp only [Fin.sum_univ_three, nrm2Of232, psiMat232, u0Of232, u1Of232, bVec232_0,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num

private lemma p232_cell_12 :
    -p232 1 1 0 (e232 (Sum.inl (a1_232, a2_232))) + p232 2 1 1 (e232 (Sum.inl (a1_232, a2_232))) =
    -(260422601556424324231459 : ℝ) / 921513324036948149793312 := by
  have hB12 : bob232 (e232 (Sum.inl (a1_232, a2_232))) 1 = rank1Proj3 (bVec232 1) := by
    simp [bob232, e232, a1_232, a2_232]
  rw [p232_joint_eq 0 1 _ _ _ rfl hB12, p232_joint_eq 1 2 _ _ _ rfl hB12]
  simp only [Fin.sum_univ_three, nrm2Of232, psiMat232, u0Of232, u1Of232, bVec232_1,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num

private lemma p232_cell_21 :
    -p232 2 1 0 (e232 (Sum.inl (a2_232, a1_232))) + p232 1 1 1 (e232 (Sum.inl (a2_232, a1_232))) =
    -(246244786703885168897221601 : ℝ) / 4818431676443114690834758560 := by
  have hB21 : bob232 (e232 (Sum.inl (a2_232, a1_232))) 1 = rank1Proj3 (bVec232 2) := by
    simp [bob232, e232, a1_232, a2_232]
  rw [p232_joint_eq 0 2 _ _ _ rfl hB21, p232_joint_eq 1 1 _ _ _ rfl hB21]
  simp only [Fin.sum_univ_three, nrm2Of232, psiMat232, u0Of232, u1Of232, bVec232_2,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num

private lemma p232_cell_22 :
    -p232 2 1 0 (e232 (Sum.inl (a2_232, a2_232))) + p232 2 1 1 (e232 (Sum.inl (a2_232, a2_232))) =
    -(323438781532559167 : ℝ) / 6161880506161903380 := by
  have hB22 : bob232 (e232 (Sum.inl (a2_232, a2_232))) 1 = rank1Proj3 (bVec232 3) := by
    simp [bob232, e232, a2_232]
  rw [p232_joint_eq 0 2 _ _ _ rfl hB22, p232_joint_eq 1 2 _ _ _ rfl hB22]
  simp only [Fin.sum_univ_three, nrm2Of232, psiMat232, u0Of232, u1Of232, bVec232_3,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num

private lemma p232_cell_star :
    -(nrm2Of232⁻¹ * ∑ i : Fin 3, (∑ j : Fin 3, psiMat232 i j * bVec232 4 j) ^ 2) +
    (p232 1 1 0 (e232 (Sum.inr ())) + p232 2 1 0 (e232 (Sum.inr ())) +
     p232 1 1 1 (e232 (Sum.inr ())) + p232 2 1 1 (e232 (Sum.inr ()))) =
    -(5461254286370454880 : ℝ) / 80372932558082138169 := by
  have hBst : bob232 (e232 (Sum.inr ())) 1 = rank1Proj3 (bVec232 4) := by simp [bob232, e232]
  rw [p232_joint_eq 0 1 _ _ _ rfl hBst, p232_joint_eq 0 2 _ _ _ rfl hBst,
      p232_joint_eq 1 1 _ _ _ rfl hBst, p232_joint_eq 1 2 _ _ _ rfl hBst]
  simp only [Fin.sum_univ_three, nrm2Of232, psiMat232, u0Of232, u1Of232, bVec232_4,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- **Theorem 18(2) — Exact Rational ZCG Bell Violation (`F̃(p232) < 0`):** -/
theorem evalBell_p232_eq :
    evalBell (facetFamilyTwo 3 (by omega)) p232 =
      -(444138195255541222984349433546143054663471 : ℝ) /
        46809734303727987379835543365766835936290436 := by
  unfold evalBell
  rw [show (facetFamilyTwo 3 (by omega)).g₀ = 1 from rfl,
      p232_eval_part1, p232_eval_part2, p232_eval_part3,
      p232_cell_11, p232_cell_12, p232_cell_21, p232_cell_22]
  have hregrp :
      (1 : ℝ) + -(14863739284793539 : ℝ) / 63750095227509132 +
      -(nrm2Of232⁻¹ * ∑ i : Fin 3, (∑ j : Fin 3, psiMat232 i j * bVec232 4 j) ^ 2) +
      (-(578253281989370903635 : ℝ) / 1794788305987678347762 +
       -(260422601556424324231459 : ℝ) / 921513324036948149793312 +
       -(246244786703885168897221601 : ℝ) / 4818431676443114690834758560 +
       -(323438781532559167 : ℝ) / 6161880506161903380 +
       (p232 1 1 0 (e232 (Sum.inr ())) + p232 2 1 0 (e232 (Sum.inr ())) +
        p232 1 1 1 (e232 (Sum.inr ())) + p232 2 1 1 (e232 (Sum.inr ())))) =
      1 + -(14863739284793539 : ℝ) / 63750095227509132 +
      -(578253281989370903635 : ℝ) / 1794788305987678347762 +
      -(260422601556424324231459 : ℝ) / 921513324036948149793312 +
      -(246244786703885168897221601 : ℝ) / 4818431676443114690834758560 +
      -(323438781532559167 : ℝ) / 6161880506161903380 +
      (-(nrm2Of232⁻¹ * ∑ i : Fin 3, (∑ j : Fin 3, psiMat232 i j * bVec232 4 j) ^ 2) +
       (p232 1 1 0 (e232 (Sum.inr ())) + p232 2 1 0 (e232 (Sum.inr ())) +
        p232 1 1 1 (e232 (Sum.inr ())) + p232 2 1 1 (e232 (Sum.inr ())))) := by ring
  rw [hregrp, p232_cell_star]
  norm_num

theorem not_isLocalOn_p232 : ¬ IsLocalOn Finset.univ p232 := fun hloc => by
  have hnn := evalBell_nonneg_of_isLocalOn (facetFamilyTwo 3 (by omega)) hloc
  rw [evalBell_p232_eq] at hnn
  norm_num at hnn

/-- Helper: real unit vector gives nonzero complex norm squared `= 1` for
`exists_eigval_of_comm_rank1`. -/
lemma norm_sq_ofReal_unit3 {u : Fin 3 → ℝ} (hu : ∑ i : Fin 3, (u i) ^ 2 = 1) :
    (∑ k : Fin 3, star (u k : ℂ) * (u k : ℂ)) ≠ 0 := by
  have h1 : (∑ k : Fin 3, star (u k : ℂ) * (u k : ℂ)) = 1 := by
    have hterm : ∀ k : Fin 3, star (u k : ℂ) * (u k : ℂ) = (((u k) ^ 2 : ℝ) : ℂ) := fun k => by
      simp only [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    simp_rw [hterm, ← Complex.ofReal_sum, hu, Complex.ofReal_one]
  rw [h1]; exact one_ne_zero

/-- **Theorem 18(2) — Alice algebraic irreducibility on `ℂ^3`:** Trivial commutant `ℂ I_3`. -/
theorem commutant_alice232_eq_scalar {T : Matrix (Fin 3) (Fin 3) ℂ}
    (hcomm : ∀ x a, T * alice232 x a = alice232 x a * T) :
    ∃ μ : ℂ, T = μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have hU0_col_unit : ∀ a : Fin 3, ∑ i : Fin 3, (u0Of232 i a) ^ 2 = 1 := fun a => by
    have haa := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M a a) orth_U0_transpose_mul
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte] at haa
    simpa only [sq] using haa
  have hU1_col0_unit : ∑ i : Fin 3, (u1Of232 i 0) ^ 2 = 1 := by
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) orth_U1_transpose_mul
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte] at h00
    simpa only [sq] using h00
  have heig : ∀ a : Fin 3, ∃ la : ℂ, T *ᵥ (fun i => (u0Of232 i a : ℂ)) =
    la • (fun i => (u0Of232 i a : ℂ)) :=
    fun a => exists_eigval_of_comm_rank1 one_ne_zero (norm_sq_ofReal_unit3 (hU0_col_unit a))
      (by simpa [alice232, rank1Proj3] using hcomm 0 a)
  choose lam hlam using heig
  rcases exists_eigval_of_comm_rank1 one_ne_zero (norm_sq_ofReal_unit3 hU1_col0_unit)
    (by simpa [alice232, rank1Proj3] using hcomm 1 0) with ⟨μ, hμ⟩
  let B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (u0Of232 i j : ℂ)
  let Binv : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (u0Of232 j i : ℂ)
  have hL : Binv * B = 1 := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) orth_U0_transpose_mul
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij
    simp only [Binv, B, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, hij]
    split_ifs <;> simp
  have hR : B * Binv = 1 := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) orth_U0_mul_transpose
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij
    simp only [Binv, B, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, hij]
    split_ifs <;> simp
  refine ⟨μ, eq_smul_one_of_eigenvector_basis hL hR hlam hμ ?_⟩
  intro j h0
  have hre := congrArg Complex.re h0
  simp only [Binv, Matrix.mulVec, dotProduct, Matrix.of_apply, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, Complex.ofReal_re, Complex.zero_re] at hre
  clear h0
  revert j hre
  refine forall_fin_three ?_ ?_ ?_ <;> intro hre <;>
  · simp only [Fin.sum_univ_three, u0Of232, u1Of232, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hre
    norm_num at hre

/-- Explicit exact rational inverse `Binv` of the Bob basis matrix `[b_0, b_3, b_4]` for
`(2, 3, 2)`. -/
noncomputable def bobBasis232 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(-128 : ℝ) / 137, (-8 : ℝ) / 33, (0 : ℝ);
     48 / 137, 8 / 33, 40 / 41;
     -9 / 137, 31 / 33, 9 / 41]

/-- Auxiliary definition `bobBasisInv232` in `StrengtheningWitnesses`. -/
noncomputable def bobBasisInv232 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(-10001 : ℝ) / 9740, 1233 / 19480, -137 / 487;
     -3267 / 19480, -594 / 2435, 528 / 487;
     1599 / 3896, 4141 / 3896, -82 / 487]

lemma bobBasis232_inv_left : bobBasisInv232 * bobBasis232 = 1 := by
  ext i j; revert i j
  refine forall_fin_three ?_ ?_ ?_ <;> refine forall_fin_three ?_ ?_ ?_ <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
      bobBasisInv232, bobBasis232, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num

lemma bobBasis232_inv_right : bobBasis232 * bobBasisInv232 = 1 := by
  ext i j; revert i j
  refine forall_fin_three ?_ ?_ ?_ <;> refine forall_fin_three ?_ ?_ ?_ <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
      bobBasisInv232, bobBasis232, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num

/-- **Theorem 18(2) — Bob algebraic irreducibility on `ℂ^3`:** Trivial commutant `ℂ I_3`. -/
theorem commutant_bob232_eq_scalar {T : Matrix (Fin 3) (Fin 3) ℂ}
    (hcomm : ∀ y b, T * bob232 y b = bob232 y b * T) :
    ∃ μ : ℂ, T = μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  let e := equivTwo 3 (by omega)
  let a1 : PosFin 3 := ⟨1, by decide⟩
  let a2 : PosFin 3 := ⟨2, by decide⟩
  have hB0 : bob232 (e (Sum.inl (a1, a1))) 1 = rank1Proj3 (bVec232 0) := by simp [bob232, e, a1]
  have hB1 : bob232 (e (Sum.inl (a1, a2))) 1 = rank1Proj3 (bVec232 1) := by simp [bob232, e, a1, a2]
  have hB3 : bob232 (e (Sum.inl (a2, a2))) 1 = rank1Proj3 (bVec232 3) := by simp [bob232, e, a2]
  have hB4 : bob232 (e (Sum.inr ())) 1 = rank1Proj3 (bVec232 4) := by simp [bob232, e]
  have hc0 := hcomm (e (Sum.inl (a1, a1))) 1; rw [hB0] at hc0
  have hc1 := hcomm (e (Sum.inl (a1, a2))) 1; rw [hB1] at hc1
  have hc3 := hcomm (e (Sum.inl (a2, a2))) 1; rw [hB3] at hc3
  have hc4 := hcomm (e (Sum.inr ())) 1; rw [hB4] at hc4
  rcases exists_eigval_of_comm_rank1 one_ne_zero (norm_sq_ofReal_unit3 (bVec232_unit 0))
    (by simpa [rank1Proj3] using hc0) with ⟨l0, hl0⟩
  rcases exists_eigval_of_comm_rank1 one_ne_zero (norm_sq_ofReal_unit3 (bVec232_unit 3))
    (by simpa [rank1Proj3] using hc3) with ⟨l3, hl3⟩
  rcases exists_eigval_of_comm_rank1 one_ne_zero (norm_sq_ofReal_unit3 (bVec232_unit 4))
    (by simpa [rank1Proj3] using hc4) with ⟨l4, hl4⟩
  rcases exists_eigval_of_comm_rank1 one_ne_zero (norm_sq_ofReal_unit3 (bVec232_unit 1))
    (by simpa [rank1Proj3] using hc1) with ⟨μ, hμ⟩
  let B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (bobBasis232 i j : ℂ)
  let Binv : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (bobBasisInv232 i j : ℂ)
  have hL : Binv * B = 1 := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) bobBasis232_inv_left
    simp only [Matrix.mul_apply, Matrix.one_apply] at hij
    simp only [Binv, B, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, hij]
    split_ifs <;> simp
  have hR : B * Binv = 1 := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) bobBasis232_inv_right
    simp only [Matrix.mul_apply, Matrix.one_apply] at hij
    simp only [Binv, B, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, hij]
    split_ifs <;> simp
  refine ⟨μ, eq_smul_one_of_eigenvector_basis hL hR (lam := ![l0, l3, l4]) ?_ hμ ?_⟩
  · refine forall_fin_three ?_ ?_ ?_
    · have hc : (fun i => B i 0) = (fun i => (bVec232 0 i : ℂ)) := by
        ext i; revert i
        refine forall_fin_three ?_ ?_ ?_ <;>
          simp only [B, bobBasis232, bVec232_0, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [hc]; exact hl0
    · have hc : (fun i => B i 1) = (fun i => (bVec232 3 i : ℂ)) := by
        ext i; revert i
        refine forall_fin_three ?_ ?_ ?_ <;>
          simp only [B, bobBasis232, bVec232_3, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [hc]; exact hl3
    · have hc : (fun i => B i 2) = (fun i => (bVec232 4 i : ℂ)) := by
        ext i; revert i
        refine forall_fin_three ?_ ?_ ?_ <;>
          simp only [B, bobBasis232, bVec232_4, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [hc]; exact hl4
  · intro j h0
    have hre := congrArg Complex.re h0
    simp only [Binv, Matrix.mulVec, dotProduct, Matrix.of_apply, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, Complex.ofReal_re, Complex.zero_re] at hre
    clear h0
    revert j hre
    refine forall_fin_three ?_ ?_ ?_ <;> intro hre <;>
    · simp only [Fin.sum_univ_three, bobBasisInv232, bVec232_1, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hre
      norm_num at hre

end Witness232

end SharpBell

end

end Papers.bell_setting_bound
