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

public import Papers.bell_setting_bound.FacetTwo
public import Papers.bell_setting_bound.FacetMulti

/-!
# Universal Rational `(3, 4, 5)` Two-Qubit CHSH Violation — Proposition 9

Constructs a single purely rational two-qubit strategy (`d_A = d_B = 2`, zero square roots)
violating both `facetFamilyTwo` (`X = 2`) and `facetFamilyMulti` (`X ≥ 3`) to
`evalBell F pQ = -1 / 5 < 0` identically for all `X, A, B ≥ 2`.
-/

namespace Papers.bell_setting_bound

@[expose] public section

namespace SharpBell

open scoped BigOperators ComplexOrder Matrix Kronecker

/-! ### Exact rational `(3, 4, 5)` two-qubit building blocks -/

/-- Unnormalized Bell vector `|00⟩ + |11⟩` on `Fin 2 × Fin 2`. -/
def vPhi : Fin 2 × Fin 2 → ℂ := fun p => if p.1 = p.2 then 1 else 0

/-- Maximally entangled two-qubit Bell state `ρ_Q = (1/2) |Φ⁺⟩⟨Φ⁺|`. -/
noncomputable def rhoQ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • Matrix.vecMulVec vPhi (star vPhi)

lemma isDensityMatrix_rhoQ : IsDensityMatrix rhoQ := by
  refine ⟨posSemidef_smul_vecMulVec (by norm_num) vPhi, ?_⟩
  rw [rhoQ, Matrix.trace_smul, smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, vPhi, show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, star_one, star_zero,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  norm_num

/-- Exact Born-rule trace formula for `rhoQ`:
`Tr[ρ_Q (M ⊗ N)] = (1/2) ∑_{i, j : Fin 2} M j i * N j i`. -/
lemma trace_rhoQ_kronecker (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    (rhoQ * (M ⊗ₖ N)).trace =
      ((1 / 2 : ℝ) : ℂ) * ∑ i : Fin 2, ∑ j : Fin 2, M j i * N j i := by
  simp only [rhoQ, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Matrix.kroneckerMap_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, vPhi, show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, star_one, star_zero]
  ring

/-- Rank-1 real outer product `c • (v vᵀ)` as a `2 × 2` complex matrix. -/
def rank1Proj (c : ℝ) (v : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((c : ℝ) : ℂ) • Matrix.vecMulVec (fun i => (v i : ℂ)) (star fun i => (v i : ℂ))

lemma rank1Proj_apply (c : ℝ) (v : Fin 2 → ℝ) (i j : Fin 2) :
    rank1Proj c v i j = ((c * (v i * v j) : ℝ) : ℂ) := by
  simp only [rank1Proj, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Complex.star_def, Complex.conj_ofReal, smul_eq_mul, Complex.ofReal_mul]

lemma posSemidef_rank1Proj {c : ℝ} (hc : 0 ≤ c) (v : Fin 2 → ℝ) :
    (rank1Proj c v).PosSemidef :=
  posSemidef_smul_vecMulVec hc (fun i => (v i : ℂ))

/-- Auxiliary definition `pAr` in `RationalCHSH`. -/
def pAr : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![rank1Proj 1 ![1, 0], rank1Proj 1 ![0, 1]]

/-- Auxiliary definition `pAc` in `RationalCHSH`. -/
noncomputable def pAc : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![rank1Proj (1 / 2) ![1, 1], rank1Proj (1 / 2) ![1, -1]]

/-- Auxiliary definition `pB1` in `RationalCHSH`. -/
noncomputable def pB1 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![rank1Proj (1 / 10) ![3, -1], rank1Proj (1 / 10) ![1, 3]]

/-- Auxiliary definition `pB2` in `RationalCHSH`. -/
noncomputable def pB2 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![rank1Proj (1 / 5) ![1, -2], rank1Proj (1 / 5) ![2, 1]]

/-- Auxiliary definition `pDet0` in `RationalCHSH`. -/
def pDet0 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, 0]

/-- Auxiliary definition `pDet1` in `RationalCHSH`. -/
def pDet1 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![0, 1]

lemma pAr_zero : pAr 0 = rank1Proj 1 ![1, 0] := rfl
lemma pAr_one : pAr 1 = rank1Proj 1 ![0, 1] := rfl
lemma pAc_zero : pAc 0 = rank1Proj (1 / 2) ![1, 1] := rfl
lemma pAc_one : pAc 1 = rank1Proj (1 / 2) ![1, -1] := rfl
lemma pB1_zero : pB1 0 = rank1Proj (1 / 10) ![3, -1] := rfl
lemma pB1_one : pB1 1 = rank1Proj (1 / 10) ![1, 3] := rfl
lemma pB2_zero : pB2 0 = rank1Proj (1 / 5) ![1, -2] := rfl
lemma pB2_one : pB2 1 = rank1Proj (1 / 5) ![2, 1] := rfl
lemma pDet0_zero : pDet0 0 = 1 := rfl
lemma pDet0_one : pDet0 1 = 0 := rfl
lemma pDet1_zero : pDet1 0 = 0 := rfl
lemma pDet1_one : pDet1 1 = 1 := rfl

lemma isPOVM_pair_rank1Proj {c₀ c₁ : ℝ} {v₀ v₁ : Fin 2 → ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (h00 : c₀ * (v₀ 0 * v₀ 0) + c₁ * (v₁ 0 * v₁ 0) = 1)
    (h01 : c₀ * (v₀ 0 * v₀ 1) + c₁ * (v₁ 0 * v₁ 1) = 0)
    (h10 : c₀ * (v₀ 1 * v₀ 0) + c₁ * (v₁ 1 * v₁ 0) = 0)
    (h11 : c₀ * (v₀ 1 * v₀ 1) + c₁ * (v₁ 1 * v₁ 1) = 1) :
    IsPOVM ![rank1Proj c₀ v₀, rank1Proj c₁ v₁] := by
  refine ⟨Fin.forall_fin_two.mpr ⟨posSemidef_rank1Proj hc₀ v₀, posSemidef_rank1Proj hc₁ v₁⟩, ?_⟩
  rw [Fin.sum_univ_two]
  ext i j
  apply Complex.ext
  · revert i j
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩ <;>
      simp only [Matrix.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, rank1Proj_apply,
        Matrix.one_apply, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        ↓reduceIte, Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re]
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  · simp only [Matrix.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, rank1Proj_apply,
      Matrix.one_apply, Complex.add_im, Complex.ofReal_im, add_zero]
    split_ifs <;> simp

lemma isPOVM_pAr : IsPOVM pAr :=
  isPOVM_pair_rank1Proj (by norm_num) (by norm_num)
    (by simp only [Matrix.cons_val_zero]; norm_num)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)

lemma isPOVM_pAc : IsPOVM pAc :=
  isPOVM_pair_rank1Proj (by norm_num) (by norm_num)
    (by simp only [Matrix.cons_val_zero]; norm_num)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)

lemma isPOVM_pB1 : IsPOVM pB1 :=
  isPOVM_pair_rank1Proj (by norm_num) (by norm_num)
    (by simp only [Matrix.cons_val_zero]; norm_num)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)

lemma isPOVM_pB2 : IsPOVM pB2 :=
  isPOVM_pair_rank1Proj (by norm_num) (by norm_num)
    (by simp only [Matrix.cons_val_zero]; norm_num)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)

lemma isPOVM_pDet0 : IsPOVM pDet0 := by
  refine ⟨Fin.forall_fin_two.mpr ⟨Matrix.PosSemidef.one, Matrix.PosSemidef.zero⟩, ?_⟩
  rw [Fin.sum_univ_two, pDet0_zero, pDet0_one, add_zero]

lemma isPOVM_pDet1 : IsPOVM pDet1 := by
  refine ⟨Fin.forall_fin_two.mpr ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.one⟩, ?_⟩
  rw [Fin.sum_univ_two, pDet1_zero, pDet1_one, zero_add]

/-- Pad a binary qubit POVM to `O ≥ 2` outcomes by setting outcomes `o ≥ 2` to `0`. -/
def padPOVM {O : ℕ} (_hO : 2 ≤ O) (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :
    Fin O → Matrix (Fin 2) (Fin 2) ℂ :=
  fun o => if h : o.val < 2 then P ⟨o.val, h⟩ else 0

lemma isPOVM_padPOVM {O : ℕ} (hO : 2 ≤ O) {P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ}
    (hP : IsPOVM P) : IsPOVM (padPOVM hO P) := by
  refine ⟨fun o => by
    unfold padPOVM; split_ifs with h
    · exact hP.1 ⟨o.val, h⟩
    · exact Matrix.PosSemidef.zero, ?_⟩
  have h01 : (∑ o : Fin O, padPOVM hO P o) = P 0 + P 1 := by
    let o0 : Fin O := ⟨0, by omega⟩
    let o1 : Fin O := ⟨1, by omega⟩
    have hne : o0 ≠ o1 := by intro h; exact absurd (congrArg Fin.val h) (by simp [o0, o1])
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o0)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ o1⟩)]
    have hrest : (∑ o ∈ (Finset.univ.erase o0).erase o1, padPOVM hO P o) = 0 := by
      refine Finset.sum_eq_zero fun o ho => ?_
      have hne1 : o ≠ o1 := (Finset.mem_erase.mp ho).1
      have hne0 : o ≠ o0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ho).2).1
      have hge : ¬ o.val < 2 := by
        intro hlt
        have hv0 : o.val ≠ 0 := fun hv => hne0 (Fin.ext hv)
        have hv1 : o.val ≠ 1 := fun hv => hne1 (Fin.ext hv)
        omega
      simp [padPOVM, hge]
    rw [hrest, add_zero]
    simp [padPOVM, o0, o1]
  rw [h01, ← Fin.sum_univ_two, hP.2]

/-- Real Born probability of two qubit operators on `rhoQ`. -/
noncomputable def bornQ (M N : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ((rhoQ * (M ⊗ₖ N)).trace).re

lemma bornQ_ofReal_eq (M N : Matrix (Fin 2) (Fin 2) ℂ)
    (hIm : ((rhoQ * (M ⊗ₖ N)).trace).im = 0) :
    (bornQ M N : ℂ) = (rhoQ * (M ⊗ₖ N)).trace := by
  apply Complex.ext
  · simp [bornQ]
  · simp [hIm]

lemma bornQ_im_zero_of_real_entries (M N : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ i j, (M i j).im = 0) (hN : ∀ i j, (N i j).im = 0) :
    ((rhoQ * (M ⊗ₖ N)).trace).im = 0 := by
  rw [trace_rhoQ_kronecker, Complex.im_ofReal_mul]
  simp only [Complex.im_sum]
  have h0 : ∀ i j : Fin 2, (M j i * N j i).im = 0 := fun i j => by
    simp [Complex.mul_im, hM j i, hN j i]
  simp [h0]

lemma real_entries_rank1Proj (c : ℝ) (v : Fin 2 → ℝ) (i j : Fin 2) :
    (rank1Proj c v i j).im = 0 := by
  rw [rank1Proj_apply, Complex.ofReal_im]

lemma real_entries_pAr (o i j : Fin 2) : (pAr o i j).im = 0 := by
  revert o
  exact Fin.forall_fin_two.mpr ⟨real_entries_rank1Proj _ _ i j, real_entries_rank1Proj _ _ i j⟩

lemma real_entries_pAc (o i j : Fin 2) : (pAc o i j).im = 0 := by
  revert o
  exact Fin.forall_fin_two.mpr ⟨real_entries_rank1Proj _ _ i j, real_entries_rank1Proj _ _ i j⟩

lemma real_entries_pB1 (o i j : Fin 2) : (pB1 o i j).im = 0 := by
  revert o
  exact Fin.forall_fin_two.mpr ⟨real_entries_rank1Proj _ _ i j, real_entries_rank1Proj _ _ i j⟩

lemma real_entries_pB2 (o i j : Fin 2) : (pB2 o i j).im = 0 := by
  revert o
  exact Fin.forall_fin_two.mpr ⟨real_entries_rank1Proj _ _ i j, real_entries_rank1Proj _ _ i j⟩

lemma real_entries_pDet0 (o i j : Fin 2) : (pDet0 o i j).im = 0 := by
  revert o
  refine Fin.forall_fin_two.mpr ⟨?_, by simp [pDet0_one]⟩
  simp only [pDet0_zero, Matrix.one_apply]
  split_ifs <;> simp

lemma real_entries_pDet1 (o i j : Fin 2) : (pDet1 o i j).im = 0 := by
  revert o
  refine Fin.forall_fin_two.mpr ⟨by simp [pDet1_zero], ?_⟩
  simp only [pDet1_one, Matrix.one_apply]
  split_ifs <;> simp

lemma real_entries_padPOVM {O : ℕ} (hO : 2 ≤ O) {P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ}
    (hP : ∀ o i j, (P o i j).im = 0) (o : Fin O) (i j : Fin 2) :
    (padPOVM hO P o i j).im = 0 := by
  unfold padPOVM; split_ifs with h
  · exact hP ⟨o.val, h⟩ i j
  · simp

/-! ### Exact rational Born-rule values for the `(3, 4, 5)` CHSH strategy -/

lemma bornQ_rank1Proj_rank1Proj (c₁ c₂ : ℝ) (v₁ v₂ : Fin 2 → ℝ) :
    bornQ (rank1Proj c₁ v₁) (rank1Proj c₂ v₂) =
      (1 / 2 : ℝ) * (c₁ * c₂) * (v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1) ^ 2 := by
  simp only [bornQ, trace_rhoQ_kronecker, rank1Proj_apply, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, Complex.ofReal_re]
  simp only [Fin.sum_univ_two]
  ring

lemma bornQ_rank1Proj_one (c : ℝ) (v : Fin 2 → ℝ) :
    bornQ (rank1Proj c v) 1 = (1 / 2 : ℝ) * c * (v 0 ^ 2 + v 1 ^ 2) := by
  simp only [bornQ, trace_rhoQ_kronecker, Fin.sum_univ_two, rank1Proj_apply,
    Matrix.one_apply, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
    ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, ← Complex.ofReal_add,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

lemma bornQ_one_rank1Proj (c : ℝ) (v : Fin 2 → ℝ) :
    bornQ 1 (rank1Proj c v) = (1 / 2 : ℝ) * c * (v 0 ^ 2 + v 1 ^ 2) := by
  simp only [bornQ, trace_rhoQ_kronecker, Fin.sum_univ_two, rank1Proj_apply,
    Matrix.one_apply, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
    ↓reduceIte, one_mul, zero_mul, add_zero, zero_add, ← Complex.ofReal_add,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

lemma bornQ_pAr1_I : bornQ (pAr 1) 1 = 1 / 2 := by
  rw [pAr_one, bornQ_rank1Proj_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

lemma bornQ_pAc1_I : bornQ (pAc 1) 1 = 1 / 2 := by
  rw [pAc_one, bornQ_rank1Proj_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

lemma bornQ_I_pB1_1 : bornQ 1 (pB1 1) = 1 / 2 := by
  rw [pB1_one, bornQ_one_rank1Proj]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

lemma bornQ_I_pB2_1 : bornQ 1 (pB2 1) = 1 / 2 := by
  rw [pB2_one, bornQ_one_rank1Proj]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

lemma bornQ_I_I : bornQ 1 1 = 1 := by
  simp only [bornQ, trace_rhoQ_kronecker, Fin.sum_univ_two, Matrix.one_apply,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
    mul_one, mul_zero, add_zero, zero_add, Complex.re_ofReal_mul, Complex.add_re,
    Complex.one_re]
  norm_num

lemma bornQ_pAr1_pB1_1 : bornQ (pAr 1) (pB1 1) = 9 / 20 := by
  rw [pAr_one, pB1_one, bornQ_rank1Proj_rank1Proj]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

lemma bornQ_pAc1_pB1_1 : bornQ (pAc 1) (pB1 1) = 1 / 10 := by
  rw [pAc_one, pB1_one, bornQ_rank1Proj_rank1Proj]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

lemma bornQ_pAr1_pB2_1 : bornQ (pAr 1) (pB2 1) = 1 / 10 := by
  rw [pAr_one, pB2_one, bornQ_rank1Proj_rank1Proj]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

lemma bornQ_pAc1_pB2_1 : bornQ (pAc 1) (pB2 1) = 1 / 20 := by
  rw [pAc_one, pB2_one, bornQ_rank1Proj_rank1Proj]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

lemma bornQ_pAc0_pB1_1 : bornQ (pAc 0) (pB1 1) = 2 / 5 := by
  rw [pAc_zero, pB1_one, bornQ_rank1Proj_rank1Proj]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

lemma bornQ_pAc0_pB2_1 : bornQ (pAc 0) (pB2 1) = 9 / 20 := by
  rw [pAc_zero, pB2_one, bornQ_rank1Proj_rank1Proj]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

lemma bornQ_pAr0_pB2_1 : bornQ (pAr 0) (pB2 1) = 2 / 5 := by
  rw [pAr_zero, pB2_one, bornQ_rank1Proj_rank1Proj]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

lemma bornQ_zero_right (M : Matrix (Fin 2) (Fin 2) ℂ) : bornQ M 0 = 0 := by
  simp [bornQ]

lemma bornQ_zero_left (N : Matrix (Fin 2) (Fin 2) ℂ) : bornQ 0 N = 0 := by
  simp [bornQ]

lemma bornQ_sum_right {O : ℕ} (M : Matrix (Fin 2) (Fin 2) ℂ)
    {N : Fin O → Matrix (Fin 2) (Fin 2) ℂ} (hN : ∑ b : Fin O, N b = 1) :
    ∑ b : Fin O, bornQ M (N b) = bornQ M 1 := by
  unfold bornQ
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, ← kronecker_sum_right, hN]

lemma bornQ_sum_left {O : ℕ} {M : Fin O → Matrix (Fin 2) (Fin 2) ℂ} (hM : ∑ a : Fin O, M a = 1)
    (N : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ a : Fin O, bornQ (M a) N = bornQ 1 N := by
  unfold bornQ
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, ← kronecker_sum_left, hM]

/-! ### Case 1: Embedding into `facetFamilyTwo` (`X = 2`, all `A, B ≥ 2`) -/

/-- Auxiliary definition `aliceTwo` in `RationalCHSH`. -/
noncomputable def aliceTwo (A : ℕ) (hA : 2 ≤ A) : Fin 2 → Fin A → Matrix (Fin 2) (Fin 2) ℂ :=
  ![padPOVM hA pAr, padPOVM hA pAc]

lemma aliceTwo_zero (A : ℕ) (hA : 2 ≤ A) : aliceTwo A hA 0 = padPOVM hA pAr := rfl
lemma aliceTwo_one (A : ℕ) (hA : 2 ≤ A) : aliceTwo A hA 1 = padPOVM hA pAc := rfl

/-- Auxiliary definition `bobTwo` in `RationalCHSH`. -/
noncomputable def bobTwo (A B : ℕ) [NeZero A] (hA : 2 ≤ A) (hB : 2 ≤ B) :
    Fin (settingBound 2 A) → Fin B → Matrix (Fin 2) (Fin 2) ℂ :=
  fun y =>
    match (equivTwo A hA).symm y with
    | Sum.inl (i, j) =>
        if i.val.val = 1 then
          if j.val.val = 1 then padPOVM hB pB1 else padPOVM hB pDet1
        else padPOVM hB pDet0
    | Sum.inr () => padPOVM hB pB2

/-- Auxiliary definition `pQTwo` in `RationalCHSH`. -/
noncomputable def pQTwo (A B : ℕ) [NeZero A] (hA : 2 ≤ A) (hB : 2 ≤ B) :
    Behavior 2 A (settingBound 2 A) B :=
  fun a b x y => bornQ (aliceTwo A hA x a) (bobTwo A B hA hB y b)

lemma isQuantum_pQTwo (A B : ℕ) [NeZero A] (hA : 2 ≤ A) (hB : 2 ≤ B) :
    IsQuantum (pQTwo A B hA hB) := by
  refine ⟨2, 2, by omega, by omega, rhoQ, aliceTwo A hA, bobTwo A B hA hB,
    isDensityMatrix_rhoQ, ?_, ?_, ?_⟩
  · exact Fin.forall_fin_two.mpr ⟨isPOVM_padPOVM hA isPOVM_pAr, isPOVM_padPOVM hA isPOVM_pAc⟩
  · intro y
    unfold bobTwo
    cases (equivTwo A hA).symm y with
    | inl ij =>
      rcases ij with ⟨i, j⟩
      dsimp only
      split_ifs
      · exact isPOVM_padPOVM hB isPOVM_pB1
      · exact isPOVM_padPOVM hB isPOVM_pDet1
      · exact isPOVM_padPOVM hB isPOVM_pDet0
    | inr u =>
      cases u; exact isPOVM_padPOVM hB isPOVM_pB2
  · intro a b x y
    apply bornQ_ofReal_eq
    apply bornQ_im_zero_of_real_entries
    · revert x
      exact Fin.forall_fin_two.mpr
        ⟨real_entries_padPOVM hA real_entries_pAr a, real_entries_padPOVM hA real_entries_pAc a⟩
    · unfold bobTwo
      cases (equivTwo A hA).symm y with
      | inl ij =>
        rcases ij with ⟨i, j⟩
        dsimp only
        split_ifs
        · exact real_entries_padPOVM hB real_entries_pB1 b
        · exact real_entries_padPOVM hB real_entries_pDet1 b
        · exact real_entries_padPOVM hB real_entries_pDet0 b
      | inr u =>
        cases u; exact real_entries_padPOVM hB real_entries_pB2 b

private lemma padPOVM_sum_pos {O : ℕ} [NeZero O] (hO : 2 ≤ O)
    (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (f : Matrix (Fin 2) (Fin 2) ℂ → ℝ) (hf0 : f 0 = 0) :
    (∑ o : PosFin O, f (padPOVM hO P o.val)) = f (P 1) := by
  let o1 : PosFin O := ⟨⟨1, by omega⟩, by intro h; exact absurd (congrArg Fin.val h) (by simp)⟩
  rw [Finset.sum_eq_single o1]
  · simp [padPOVM, o1]
  · intro o _ ho
    have hne1 : o.val.val ≠ 1 := fun hv => ho (Subtype.ext (Fin.ext hv))
    have hne0 : o.val.val ≠ 0 := fun hv => o.property (Fin.ext hv)
    have hge : ¬ o.val.val < 2 := by omega
    simp [padPOVM, hge, hf0]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma evalBell_pQTwo_parts12 (A B : ℕ) [NeZero A] [NeZero B] [NeZero (settingBound 2 A)]
    (hA : 2 ≤ A) (hB : 2 ≤ B) :
    (∑ x : Fin 2, ∑ a : PosFin A, (facetFamilyTwo A hA).gx x a.val *
      ∑ b : Fin B, pQTwo A B hA hB a.val b x 0) = ((A : ℝ) - 2) * (1 / 2) - 1 / 2 ∧
    (∑ y : Fin (settingBound 2 A), (facetFamilyTwo A hA).c y *
      ∑ a : Fin A, ∑ b : PosFin B, pQTwo A B hA hB a b.val 0 y) = -(1 / 2) := by
  have hbob_sum : ∀ y, ∑ b : Fin B, bobTwo A B hA hB y b = 1 := fun y => by
    unfold bobTwo
    cases (equivTwo A hA).symm y with
    | inl ij =>
      rcases ij with ⟨i, j⟩
      dsimp only
      split_ifs
      · exact (isPOVM_padPOVM hB isPOVM_pB1).2
      · exact (isPOVM_padPOVM hB isPOVM_pDet1).2
      · exact (isPOVM_padPOVM hB isPOVM_pDet0).2
    | inr u => cases u; exact (isPOVM_padPOVM hB isPOVM_pB2).2
  have halice_sum : ∀ x, ∑ a : Fin A, aliceTwo A hA x a = 1 :=
    Fin.forall_fin_two.mpr ⟨(isPOVM_padPOVM hA isPOVM_pAr).2, (isPOVM_padPOVM hA isPOVM_pAc).2⟩
  constructor
  · rw [Fin.sum_univ_two]
    have hx0 : (∑ a : PosFin A, (facetFamilyTwo A hA).gx 0 a.val *
        ∑ b : Fin B, pQTwo A B hA hB a.val b 0 0) = ((A : ℝ) - 2) * (1 / 2) := by
      have hstep : ∀ a : PosFin A,
          (facetFamilyTwo A hA).gx 0 a.val * ∑ b : Fin B, pQTwo A B hA hB a.val b 0 0 =
          ((A : ℝ) - 2) * bornQ (padPOVM hA pAr a.val) 1 := by
        intro a
        simp only [facetFamilyTwo, ↓reduceIte, a.property, ne_eq, not_false_eq_true, pQTwo,
          aliceTwo_zero]
        rw [bornQ_sum_right _ (hbob_sum 0)]
      simp_rw [hstep, ← Finset.mul_sum]
      rw [padPOVM_sum_pos hA pAr (fun M => bornQ M 1) (bornQ_zero_left 1), bornQ_pAr1_I]
    have hx1 : (∑ a : PosFin A, (facetFamilyTwo A hA).gx 1 a.val *
        ∑ b : Fin B, pQTwo A B hA hB a.val b 1 0) = - (1 / 2) := by
      have hstep : ∀ a : PosFin A,
          (facetFamilyTwo A hA).gx 1 a.val * ∑ b : Fin B, pQTwo A B hA hB a.val b 1 0 =
          (-1) * bornQ (padPOVM hA pAc a.val) 1 := by
        intro a
        simp only [facetFamilyTwo, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
          a.property, ne_eq, not_false_eq_true, pQTwo, aliceTwo_one]
        rw [bornQ_sum_right _ (hbob_sum 0)]
      simp_rw [hstep, ← Finset.mul_sum]
      rw [padPOVM_sum_pos hA pAc (fun M => bornQ M 1) (bornQ_zero_left 1), bornQ_pAc1_I]
      ring
    rw [hx0, hx1]; ring
  · let e := equivTwo A hA
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, show (default : Unit) = () from rfl]
    have hinl : (∑ ij : PosFin A × PosFin A,
        (facetFamilyTwo A hA).c (e (Sum.inl ij)) *
          ∑ a : Fin A, ∑ b : PosFin B, pQTwo A B hA hB a b.val 0 (e (Sum.inl ij))) = 0 := by
      refine Finset.sum_eq_zero fun ij _ => ?_
      simp [facetFamilyTwo, e, cTwoRaw]
    rw [hinl, zero_add]
    have hstar_c : (facetFamilyTwo A hA).c (e (Sum.inr ())) = -1 := by
      simp [facetFamilyTwo, e, cTwoRaw]
    rw [hstar_c]
    have hstar_sum : (∑ a : Fin A, ∑ b : PosFin B, pQTwo A B hA hB a b.val 0 (e (Sum.inr ()))) =
        1 / 2 := by
      rw [Finset.sum_comm]
      have hinner : ∀ b : PosFin B,
          (∑ a : Fin A, pQTwo A B hA hB a b.val 0 (e (Sum.inr ()))) =
          bornQ 1 (padPOVM hB pB2 b.val) := by
        intro b
        simp only [pQTwo, bobTwo, e, Equiv.symm_apply_apply]
        exact bornQ_sum_left (halice_sum 0) _
      simp_rw [hinner]
      rw [padPOVM_sum_pos hB pB2 (fun N => bornQ 1 N) (bornQ_zero_right 1), bornQ_I_pB2_1]
    rw [hstar_sum]; ring

/-- Exact violation `evalBell (facetFamilyTwo A hA) (pQTwo A B hA hB) = -1 / 5`. -/
theorem evalBell_pQTwo (A B : ℕ) [NeZero A] [NeZero B] [NeZero (settingBound 2 A)]
    (hA : 2 ≤ A) (hB : 2 ≤ B) :
    evalBell (facetFamilyTwo A hA) (pQTwo A B hA hB) = -(1 : ℝ) / 5 := by
  let a1 : PosFin A := ⟨⟨1, by omega⟩, by intro h; exact absurd (congrArg Fin.val h) (by simp)⟩
  have hpad_sum_pos : ∀ {O : ℕ} [NeZero O] (hO : 2 ≤ O) (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (f : Matrix (Fin 2) (Fin 2) ℂ → ℝ), f 0 = 0 →
      (∑ o : PosFin O, f (padPOVM hO P o.val)) = f (P 1) :=
    fun hO P f hf0 => padPOVM_sum_pos hO P f hf0
  unfold evalBell
  obtain ⟨hpart1, hpart2⟩ := evalBell_pQTwo_parts12 A B hA hB
  -- Part 3: Joint terms over settings `y`
  have hpart3 :
      (∑ x : Fin 2, ∑ y : Fin (settingBound 2 A), ∑ a : PosFin A, ∑ b : PosFin B,
        (facetFamilyTwo A hA).u y x a.val * pQTwo A B hA hB a.val b.val x y) =
      -((A : ℝ) - 2) * (1 / 2) - 9 / 20 + 1 / 10 + 1 / 10 + 1 / 20 := by
    let e := equivTwo A hA
    rw [Finset.sum_comm, ← Equiv.sum_comp e]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
      show (default : Unit) = () from rfl]
    -- Star setting contribution: p(r=1, b2=1) + p(c=1, b2=1) = 1/10 + 1/20
    have hstar_j :
        (∑ x : Fin 2, ∑ a : PosFin A, ∑ b : PosFin B,
          (facetFamilyTwo A hA).u (e (Sum.inr ())) x a.val *
            pQTwo A B hA hB a.val b.val x (e (Sum.inr ()))) = 1 / 10 + 1 / 20 := by
      rw [Fin.sum_univ_two]
      have hs0 : (∑ a : PosFin A, ∑ b : PosFin B,
          (facetFamilyTwo A hA).u (e (Sum.inr ())) 0 a.val *
            pQTwo A B hA hB a.val b.val 0 (e (Sum.inr ()))) = 1 / 10 := by
        have hstep : ∀ a : PosFin A,
            (∑ b : PosFin B, (facetFamilyTwo A hA).u (e (Sum.inr ())) 0 a.val *
              pQTwo A B hA hB a.val b.val 0 (e (Sum.inr ()))) =
            bornQ (padPOVM hA pAr a.val) (pB2 1) := by
          intro a
          simp only [facetFamilyTwo, e, Equiv.symm_apply_apply, uTwoRaw, a.property, ne_eq,
            not_false_eq_true, ↓reduceIte, one_mul, pQTwo, aliceTwo_zero, bobTwo]
          exact hpad_sum_pos hB pB2 (fun N => bornQ (padPOVM hA pAr a.val) N) (bornQ_zero_right _)
        simp_rw [hstep]
        rw [hpad_sum_pos hA pAr (fun M => bornQ M (pB2 1)) (bornQ_zero_left _), bornQ_pAr1_pB2_1]
      have hs1 : (∑ a : PosFin A, ∑ b : PosFin B,
          (facetFamilyTwo A hA).u (e (Sum.inr ())) 1 a.val *
            pQTwo A B hA hB a.val b.val 1 (e (Sum.inr ()))) = 1 / 20 := by
        have hstep : ∀ a : PosFin A,
            (∑ b : PosFin B, (facetFamilyTwo A hA).u (e (Sum.inr ())) 1 a.val *
              pQTwo A B hA hB a.val b.val 1 (e (Sum.inr ()))) =
            bornQ (padPOVM hA pAc a.val) (pB2 1) := by
          intro a
          simp only [facetFamilyTwo, e, Equiv.symm_apply_apply, uTwoRaw, a.property, ne_eq,
            not_false_eq_true, ↓reduceIte, one_mul, pQTwo, aliceTwo_one, bobTwo]
          exact hpad_sum_pos hB pB2 (fun N => bornQ (padPOVM hA pAc a.val) N) (bornQ_zero_right _)
        simp_rw [hstep]
        rw [hpad_sum_pos hA pAc (fun M => bornQ M (pB2 1)) (bornQ_zero_left _), bornQ_pAc1_pB2_1]
      rw [hs0, hs1]
    -- Pair settings `(i, j)`: only `i = a1` is nonzero
    have hpair_j :
        (∑ i : PosFin A, ∑ j : PosFin A, ∑ x : Fin 2, ∑ a : PosFin A, ∑ b : PosFin B,
          (facetFamilyTwo A hA).u (e (Sum.inl (i, j))) x a.val *
            pQTwo A B hA hB a.val b.val x (e (Sum.inl (i, j)))) =
        -((A : ℝ) - 2) * (1 / 2) - 9 / 20 + 1 / 10 := by
      rw [Finset.sum_eq_single a1]
      · -- Split `j = a1` vs `j ≠ a1`
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a1)]
        -- Term `(a1, a1)`: `-p(r=1, b1=1) + p(c=1, b1=1) = -9/20 + 1/10`
        have h11 : (∑ x : Fin 2, ∑ a : PosFin A, ∑ b : PosFin B,
            (facetFamilyTwo A hA).u (e (Sum.inl (a1, a1))) x a.val *
              pQTwo A B hA hB a.val b.val x (e (Sum.inl (a1, a1)))) = -(9 / 20) + 1 / 10 := by
          rw [Fin.sum_univ_two]
          have h0 : (∑ a : PosFin A, ∑ b : PosFin B,
              (facetFamilyTwo A hA).u (e (Sum.inl (a1, a1))) 0 a.val *
                pQTwo A B hA hB a.val b.val 0 (e (Sum.inl (a1, a1)))) = -(9 / 20) := by
            rw [Finset.sum_eq_single a1]
            · simp only [facetFamilyTwo, e, Equiv.symm_apply_apply, uTwoRaw, ↓reduceIte,
                pQTwo, aliceTwo_zero, bobTwo, a1]
              rw [← Finset.mul_sum, hpad_sum_pos hB pB1 (fun N => bornQ (padPOVM hA pAr ⟨1,
                by omega⟩) N)
                (bornQ_zero_right _)]
              have ha1_pad : padPOVM hA pAr ⟨1, by omega⟩ = pAr 1 := by simp [padPOVM]
              rw [ha1_pad, bornQ_pAr1_pB1_1]; ring
            · intro a _ ha
              have hne : a.val ≠ a1.val := fun h => ha (Subtype.ext h)
              simp [facetFamilyTwo, e, Equiv.symm_apply_apply, uTwoRaw, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h1 : (∑ a : PosFin A, ∑ b : PosFin B,
              (facetFamilyTwo A hA).u (e (Sum.inl (a1, a1))) 1 a.val *
                pQTwo A B hA hB a.val b.val 1 (e (Sum.inl (a1, a1)))) = 1 / 10 := by
            rw [Finset.sum_eq_single a1]
            · simp only [facetFamilyTwo, e, Equiv.symm_apply_apply, uTwoRaw,
                show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, one_mul,
                pQTwo, aliceTwo_one, bobTwo, a1]
              rw [hpad_sum_pos hB pB1 (fun N => bornQ (padPOVM hA pAc ⟨1, by omega⟩) N)
                (bornQ_zero_right _)]
              have ha1_pad : padPOVM hA pAc ⟨1, by omega⟩ = pAc 1 := by simp [padPOVM]
              rw [ha1_pad, bornQ_pAc1_pB1_1]
            · intro a _ ha
              have hne : a.val ≠ a1.val := fun h => ha (Subtype.ext h)
              simp [facetFamilyTwo, e, Equiv.symm_apply_apply, uTwoRaw, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h0, h1]
        -- Terms `(a1, j)` for `j ≠ a1`: each gives `-1/2`, total `- (A - 2) * (1/2)`
        have h1j : ∀ j ∈ Finset.univ.erase a1,
            (∑ x : Fin 2, ∑ a : PosFin A, ∑ b : PosFin B,
              (facetFamilyTwo A hA).u (e (Sum.inl (a1, j))) x a.val *
                pQTwo A B hA hB a.val b.val x (e (Sum.inl (a1, j)))) = -(1 / 2) := by
          intro j hj
          have hj_ne1 : j.val.val ≠ 1 :=
            fun hv => (Finset.ne_of_mem_erase hj) (Subtype.ext (Fin.ext hv))
          have hj_ge2 : ¬ j.val.val < 2 := by
            have hne0 : j.val.val ≠ 0 := fun hv => j.property (Fin.ext hv)
            omega
          rw [Fin.sum_univ_two]
          have h0 : (∑ a : PosFin A, ∑ b : PosFin B,
              (facetFamilyTwo A hA).u (e (Sum.inl (a1, j))) 0 a.val *
                pQTwo A B hA hB a.val b.val 0 (e (Sum.inl (a1, j)))) = -(1 / 2) := by
            rw [Finset.sum_eq_single a1]
            · simp only [facetFamilyTwo, e, Equiv.symm_apply_apply, uTwoRaw, ↓reduceIte,
                pQTwo, aliceTwo_zero, bobTwo, a1, hj_ne1]
              rw [← Finset.mul_sum, hpad_sum_pos hB pDet1 (fun N => bornQ (padPOVM hA pAr ⟨1,
                by omega⟩) N)
                (bornQ_zero_right _)]
              have ha1_pad : padPOVM hA pAr ⟨1, by omega⟩ = pAr 1 := by simp [padPOVM]
              rw [ha1_pad, pDet1_one, bornQ_pAr1_I]; ring
            · intro a _ ha
              have hne : a.val ≠ a1.val := fun h => ha (Subtype.ext h)
              simp [facetFamilyTwo, e, Equiv.symm_apply_apply, uTwoRaw, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h1 : (∑ a : PosFin A, ∑ b : PosFin B,
              (facetFamilyTwo A hA).u (e (Sum.inl (a1, j))) 1 a.val *
                pQTwo A B hA hB a.val b.val 1 (e (Sum.inl (a1, j)))) = 0 := by
            rw [Finset.sum_eq_single j]
            · refine Finset.sum_eq_zero fun b _ => ?_
              simp only [pQTwo, aliceTwo_one, padPOVM, hj_ge2, dite_false, bornQ_zero_left,
                mul_zero]
            · intro a _ ha
              have hne : a.val ≠ j.val := fun h => ha (Subtype.ext h)
              simp [facetFamilyTwo, e, Equiv.symm_apply_apply, uTwoRaw, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h0, h1, add_zero]
        rw [h11, Finset.sum_congr rfl h1j, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ a1), Finset.card_univ, card_posFin,
            nsmul_eq_mul]
        have h2 : 1 ≤ A - 1 := by omega
        have h1' : 1 ≤ A := by omega
        rw [Nat.cast_sub h2, Nat.cast_sub h1']
        push_cast
        ring
      · -- `i ≠ a1`: Bob outputs `pDet0`, so all `b ∈ PosFin B` vanish
        intro i _ hi
        have hi_ne1 : i.val.val ≠ 1 := fun hv => hi (Subtype.ext (Fin.ext hv))
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun x _ =>
          Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        have hNb0 : bobTwo A B hA hB (e (Sum.inl (i, j))) b.val = 0 := by
          simp only [bobTwo, e, Equiv.symm_apply_apply, hi_ne1, ↓reduceIte, padPOVM]
          split_ifs with hlt
          · have hb1 : (⟨b.val.val, hlt⟩ : Fin 2) = 1 := by
              have hne0 : b.val.val ≠ 0 := fun hv => b.property (Fin.ext hv)
              exact Fin.ext (show b.val.val = 1 by omega)
            rw [hb1]; rfl
          · rfl
        simp [pQTwo, hNb0, bornQ_zero_right]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpair_j, hstar_j]; ring
  rw [show (facetFamilyTwo A hA).g₀ = 1 from rfl, hpart1, hpart2, hpart3]
  ring

/-! ### Case 2: Embedding into `facetFamilyMulti` (`X ≥ 3`, all `A, B ≥ 2`) -/

/-- Auxiliary definition `aliceMulti` in `RationalCHSH`. -/
noncomputable def aliceMulti (X A : ℕ) (hA : 2 ≤ A) : Fin X → Fin A → Matrix (Fin 2) (Fin 2) ℂ :=
  fun x =>
    if x.val = 0 then padPOVM hA pAc
    else if x.val = 1 then padPOVM hA pAr
    else padPOVM hA pDet0

/-- Auxiliary definition `bobMulti` in `RationalCHSH`. -/
noncomputable def bobMulti (X A B : ℕ) (hX : 3 ≤ X) (hA : 2 ≤ A) (hB : 2 ≤ B) :
    Fin (settingBound X A) → Fin B → Matrix (Fin 2) (Fin 2) ℂ :=
  fun y =>
    match (equivMulti hX hA).symm y with
    | Sum.inl i =>
        if i.val = 1 then padPOVM hB pDet1
        else if i.val = 2 then padPOVM hB pB1
        else padPOVM hB pDet0
    | Sum.inr u =>
        if u.val = (zeroUncovered hX hA).val then padPOVM hB pB2
        else padPOVM hB pDet0

/-- Auxiliary definition `pQMulti` in `RationalCHSH`. -/
noncomputable def pQMulti (X A B : ℕ) (hX : 3 ≤ X) (hA : 2 ≤ A) (hB : 2 ≤ B) :
    Behavior X A (settingBound X A) B :=
  fun a b x y => bornQ (aliceMulti X A hA x a) (bobMulti X A B hX hA hB y b)

lemma isQuantum_pQMulti (X A B : ℕ) (hX : 3 ≤ X) (hA : 2 ≤ A) (hB : 2 ≤ B) :
    IsQuantum (pQMulti X A B hX hA hB) := by
  refine ⟨2, 2, by omega, by omega, rhoQ, aliceMulti X A hA, bobMulti X A B hX hA hB,
    isDensityMatrix_rhoQ, ?_, ?_, ?_⟩
  · intro x
    unfold aliceMulti
    split_ifs
    · exact isPOVM_padPOVM hA isPOVM_pAc
    · exact isPOVM_padPOVM hA isPOVM_pAr
    · exact isPOVM_padPOVM hA isPOVM_pDet0
  · intro y
    unfold bobMulti
    cases (equivMulti hX hA).symm y with
    | inl i =>
      dsimp only
      split_ifs
      · exact isPOVM_padPOVM hB isPOVM_pDet1
      · exact isPOVM_padPOVM hB isPOVM_pB1
      · exact isPOVM_padPOVM hB isPOVM_pDet0
    | inr u =>
      dsimp only
      split_ifs
      · exact isPOVM_padPOVM hB isPOVM_pB2
      · exact isPOVM_padPOVM hB isPOVM_pDet0
  · intro a b x y
    apply bornQ_ofReal_eq
    apply bornQ_im_zero_of_real_entries
    · unfold aliceMulti
      split_ifs
      · exact real_entries_padPOVM hA real_entries_pAc a
      · exact real_entries_padPOVM hA real_entries_pAr a
      · exact real_entries_padPOVM hA real_entries_pDet0 a
    · unfold bobMulti
      cases (equivMulti hX hA).symm y with
      | inl i =>
        dsimp only
        split_ifs
        · exact real_entries_padPOVM hB real_entries_pDet1 b
        · exact real_entries_padPOVM hB real_entries_pB1 b
        · exact real_entries_padPOVM hB real_entries_pDet0 b
      | inr u =>
        dsimp only
        split_ifs
        · exact real_entries_padPOVM hB real_entries_pB2 b
        · exact real_entries_padPOVM hB real_entries_pDet0 b

/-- Rewrite a single cell's Bell contribution into the standard Eq. (69) form
`(|J_C| - 1) p_B(b ≠ 0 | C) - ∑_{j ∈ J_C} p(c_{C, j}, b ≠ 0 | j, C)` for any
normalized nonsignalling behavior `p`. -/
lemma multi_cell_contrib {X A : ℕ} [NeZero A]
    (hX : 3 ≤ X) (hA : 2 ≤ A)
    (s : SettingMulti X A hX hA)
    (N1 : Matrix (Fin 2) (Fin 2) ℂ) :
    cMultiRaw hX hA s * bornQ 1 N1
      + ∑ x : Fin X, ∑ a : PosFin A,
          uMultiRaw hX hA s x a.val * bornQ (aliceMulti X A hA x a.val) N1 =
    (((fixedCoords hX hA s).card : ℝ) - 1) * bornQ 1 N1
      - ∑ j ∈ fixedCoords hX hA s, bornQ (aliceMulti X A hA j (cellVal hX hA s j)) N1 := by
  have halice_sum : ∀ x : Fin X, ∑ a : Fin A, aliceMulti X A hA x a = 1 := fun x => by
    unfold aliceMulti; split_ifs
    · exact (isPOVM_padPOVM hA isPOVM_pAc).2
    · exact (isPOVM_padPOVM hA isPOVM_pAr).2
    · exact (isPOVM_padPOVM hA isPOVM_pDet0).2
  have hcoord : ∀ j ∈ fixedCoords hX hA s,
      (if (0 : Fin A) ≠ cellVal hX hA s j then (1 : ℝ) else 0) * bornQ 1 N1
        + ∑ a : PosFin A,
            ((if a.val ≠ cellVal hX hA s j then (1 : ℝ) else 0) -
             (if (0 : Fin A) ≠ cellVal hX hA s j then (1 : ℝ) else 0)) *
              bornQ (aliceMulti X A hA j a.val) N1 =
      bornQ 1 N1 - bornQ (aliceMulti X A hA j (cellVal hX hA s j)) N1 := by
    intro j _
    have htot : bornQ 1 N1 =
        bornQ (aliceMulti X A hA j 0) N1 +
          ∑ a : PosFin A, bornQ (aliceMulti X A hA j a.val) N1 := by
      rw [← sum_fin_eq_zero_add_pos (fun a => bornQ (aliceMulti X A hA j a) N1),
          bornQ_sum_left (halice_sum j) N1]
    by_cases hc0 : cellVal hX hA s j = 0
    · rw [hc0]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, zero_add, sub_zero]
      have hpos : ∀ a : PosFin A, (if a.val ≠ 0 then (1 : ℝ) else 0) = 1 :=
        fun a => ite_eq_left a.property
      simp_rw [hpos, one_mul]
      linarith
    · have hne0 : (0 : Fin A) ≠ cellVal hX hA s j := Ne.symm hc0
      simp only [hne0, ne_eq, not_false_eq_true, ↓reduceIte, one_mul]
      have hsum_neg :
          (∑ a : PosFin A,
            ((if a.val ≠ cellVal hX hA s j then (1 : ℝ) else 0) - 1) *
              bornQ (aliceMulti X A hA j a.val) N1) =
          - bornQ (aliceMulti X A hA j (cellVal hX hA s j)) N1 := by
        rw [Finset.sum_eq_single ⟨cellVal hX hA s j, hc0⟩]
        · simp
        · intro a _ ha
          have hne : a.val ≠ cellVal hX hA s j := fun h => ha (Subtype.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum_neg]; ring
  unfold cMultiRaw uMultiRaw
  have hfilt :
      (∑ x : Fin X, ∑ a : PosFin A,
        (if x ∈ fixedCoords hX hA s then
          (if a.val ≠ cellVal hX hA s x then (1 : ℝ) else 0) -
          (if (0 : Fin A) ≠ cellVal hX hA s x then (1 : ℝ) else 0)
        else 0) * bornQ (aliceMulti X A hA x a.val) N1) =
      ∑ j ∈ fixedCoords hX hA s, ∑ a : PosFin A,
        ((if a.val ≠ cellVal hX hA s j then (1 : ℝ) else 0) -
         (if (0 : Fin A) ≠ cellVal hX hA s j then (1 : ℝ) else 0)) *
          bornQ (aliceMulti X A hA j a.val) N1 := by
    calc
      (∑ x : Fin X, ∑ a : PosFin A,
        (if x ∈ fixedCoords hX hA s then
          (if a.val ≠ cellVal hX hA s x then (1 : ℝ) else 0) -
          (if (0 : Fin A) ≠ cellVal hX hA s x then (1 : ℝ) else 0)
        else 0) * bornQ (aliceMulti X A hA x a.val) N1)
        = ∑ j ∈ fixedCoords hX hA s, ∑ a : PosFin A,
          (if j ∈ fixedCoords hX hA s then
            (if a.val ≠ cellVal hX hA s j then (1 : ℝ) else 0) -
            (if (0 : Fin A) ≠ cellVal hX hA s j then (1 : ℝ) else 0)
          else 0) * bornQ (aliceMulti X A hA j a.val) N1 := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
            exact Finset.sum_eq_zero fun a _ => by simp [hx]
      _ = ∑ j ∈ fixedCoords hX hA s, ∑ a : PosFin A,
          ((if a.val ≠ cellVal hX hA s j then (1 : ℝ) else 0) -
           (if (0 : Fin A) ≠ cellVal hX hA s j then (1 : ℝ) else 0)) *
            bornQ (aliceMulti X A hA j a.val) N1 := by
            refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun a _ => ?_
            simp [hj]
  rw [hfilt, sub_mul, one_mul, Finset.sum_mul]
  have hcombine :
      (∑ j ∈ fixedCoords hX hA s, (if (0 : Fin A) ≠ cellVal hX hA s j then (1 : ℝ) else 0) *
        bornQ 1 N1)
        - bornQ 1 N1
        + (∑ j ∈ fixedCoords hX hA s, ∑ a : PosFin A,
            ((if a.val ≠ cellVal hX hA s j then (1 : ℝ) else 0) -
             (if (0 : Fin A) ≠ cellVal hX hA s j then (1 : ℝ) else 0)) *
              bornQ (aliceMulti X A hA j a.val) N1) =
      (∑ j ∈ fixedCoords hX hA s,
        (bornQ 1 N1 - bornQ (aliceMulti X A hA j (cellVal hX hA s j)) N1)) - bornQ 1 N1 := by
    rw [show ∀ a b c : ℝ, a - b + c = (a + c) - b by intros; ring, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j hj => hcoord j hj
  rw [hcombine, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

private lemma evalBell_pQMulti_lines (X A : ℕ) [NeZero A]
    (hX : 3 ≤ X) (hA : 2 ≤ A) :
    let N1of : SettingMulti X A hX hA → Matrix (Fin 2) (Fin 2) ℂ
      | Sum.inl i => if i.val = 1 then 1 else if i.val = 2 then pB1 1 else 0
      | Sum.inr u => if u.val = (zeroUncovered hX hA).val then pB2 1 else 0
    (∑ i : Fin X,
      ((((fixedCoords hX hA (Sum.inl i)).card : ℝ) - 1) * bornQ 1 (N1of (Sum.inl i))
        - ∑ j ∈ fixedCoords hX hA (Sum.inl i),
            bornQ (aliceMulti X A hA j (cellVal hX hA (Sum.inl i) j)) (N1of (Sum.inl i)))) =
    -(1 / 2) - 9 / 20 + 1 / 10 := by
  intro N1of
  let i0 : Fin X := ⟨0, by omega⟩
  let i1 : Fin X := ⟨1, by omega⟩
  let i2 : Fin X := ⟨2, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; exact absurd (congrArg Fin.val h) (by simp [i0, i1])
  have hi02 : i0 ≠ i2 := by intro h; exact absurd (congrArg Fin.val h) (by simp [i0, i2])
  have hi12 : i1 ≠ i2 := by intro h; exact absurd (congrArg Fin.val h) (by simp [i1, i2])
  have hpred1 : predFin hX i1 = i0 :=
    Fin.ext (by rw [predFin_val_pos hX (by simp [i1])]; simp [i1, i0])
  have hpred2 : predFin hX i2 = i1 :=
    Fin.ext (by rw [predFin_val_pos hX (by simp [i2])]; simp [i2, i1])
  have hdet0_0 : ∀ j : Fin X, j ≠ i0 → j ≠ i1 → aliceMulti X A hA j ⟨0, by omega⟩ = 1 := by
    intro j hj0 hj1
    have hv0 : j.val ≠ 0 := fun hv => hj0 (Fin.ext hv)
    have hv1 : j.val ≠ 1 := fun hv => hj1 (Fin.ext hv)
    simp [aliceMulti, hv0, hv1, padPOVM, pDet0]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ i2⟩)]
  have hrest :
      (∑ i ∈ (Finset.univ.erase i1).erase i2,
        ((((fixedCoords hX hA (Sum.inl i)).card : ℝ) - 1) * bornQ 1 (N1of (Sum.inl i))
          - ∑ j ∈ fixedCoords hX hA (Sum.inl i),
              bornQ (aliceMulti X A hA j (cellVal hX hA (Sum.inl i) j)) (N1of (Sum.inl i)))) =
                0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hne2 : i ≠ i2 := (Finset.mem_erase.mp hi).1
    have hne1 : i ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hv1 : i.val ≠ 1 := fun hv => hne1 (Fin.ext hv)
    have hv2 : i.val ≠ 2 := fun hv => hne2 (Fin.ext hv)
    simp [N1of, hv1, hv2, bornQ_zero_right]
  rw [hrest, add_zero]
  have hL1 :
      ((((fixedCoords hX hA (Sum.inl i1)).card : ℝ) - 1) * bornQ 1 (N1of (Sum.inl i1))
        - ∑ j ∈ fixedCoords hX hA (Sum.inl i1),
            bornQ (aliceMulti X A hA j (cellVal hX hA (Sum.inl i1) j)) (N1of (Sum.inl i1))) =
      -(1 / 2) := by
    have hN1 : N1of (Sum.inl i1) = 1 := by simp [N1of, i1]
    rw [hN1, bornQ_I_I, mul_one]
    have hJ : fixedCoords hX hA (Sum.inl i1) = Finset.univ.erase i1 := rfl
    rw [hJ, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01, Finset.mem_univ i0⟩)]
    have h0 : bornQ (aliceMulti X A hA i0 (cellVal hX hA (Sum.inl i1) i0)) 1 = 1 / 2 := by
      rw [show cellVal hX hA (Sum.inl i1) i0 = ⟨1, by omega⟩ by simp [cellVal, hpred1]]
      simp only [aliceMulti, i0, ↓reduceIte, padPOVM,
        show (1 : ℕ) < 2 by omega, dite_true]
      exact bornQ_pAc1_I
    have htail :
        (∑ j ∈ (Finset.univ.erase i1).erase i0,
          bornQ (aliceMulti X A hA j (cellVal hX hA (Sum.inl i1) j)) 1) =
        (((Finset.univ.erase i1).erase i0).card : ℝ) := by
      have hall : ∀ j ∈ (Finset.univ.erase i1).erase i0,
          bornQ (aliceMulti X A hA j (cellVal hX hA (Sum.inl i1) j)) 1 = 1 := by
        intro j hj
        have hj0 : j ≠ i0 := (Finset.mem_erase.mp hj).1
        have hj1 : j ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp only [cellVal, hpred1, hj0, ↓reduceIte, hdet0_0 j hj0 hj1, bornQ_I_I]
      rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h0, htail,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi01, Finset.mem_univ i0⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i1), Finset.card_univ, Fintype.card_fin]
    have h1 : 1 ≤ X := by omega
    have h2 : 1 ≤ X - 1 := by omega
    rw [Nat.cast_sub h2, Nat.cast_sub h1]
    push_cast
    ring
  have hL2 :
      ((((fixedCoords hX hA (Sum.inl i2)).card : ℝ) - 1) * bornQ 1 (N1of (Sum.inl i2))
        - ∑ j ∈ fixedCoords hX hA (Sum.inl i2),
            bornQ (aliceMulti X A hA j (cellVal hX hA (Sum.inl i2) j)) (N1of (Sum.inl i2))) =
      -(9 / 20) + 1 / 10 := by
    have hN1 : N1of (Sum.inl i2) = pB1 1 := by simp [N1of, i2]
    rw [hN1, bornQ_I_pB1_1]
    have hJ : fixedCoords hX hA (Sum.inl i2) = Finset.univ.erase i2 := rfl
    rw [hJ, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi02, Finset.mem_univ i0⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm,
            Finset.mem_erase.mpr ⟨hi12, Finset.mem_univ i1⟩⟩)]
    have h0 : bornQ (aliceMulti X A hA i0 (cellVal hX hA (Sum.inl i2) i0)) (pB1 1) = 2 / 5 := by
      rw [show cellVal hX hA (Sum.inl i2) i0 = ⟨0, by omega⟩ by simp [cellVal, hpred2, hi01]]
      simp only [aliceMulti, i0, ↓reduceIte, padPOVM,
        show (0 : ℕ) < 2 by omega, dite_true]
      exact bornQ_pAc0_pB1_1
    have h1 : bornQ (aliceMulti X A hA i1 (cellVal hX hA (Sum.inl i2) i1)) (pB1 1) = 9 / 20 := by
      rw [show cellVal hX hA (Sum.inl i2) i1 = ⟨1, by omega⟩ by simp [cellVal, hpred2]]
      simp only [aliceMulti, i1, Nat.one_ne_zero, ↓reduceIte, padPOVM,
        show (1 : ℕ) < 2 by omega, dite_true]
      exact bornQ_pAr1_pB1_1
    have htail :
        (∑ j ∈ ((Finset.univ.erase i2).erase i0).erase i1,
          bornQ (aliceMulti X A hA j (cellVal hX hA (Sum.inl i2) j)) (pB1 1)) =
        ((((Finset.univ.erase i2).erase i0).erase i1).card : ℝ) * (1 / 2) := by
      have hall : ∀ j ∈ ((Finset.univ.erase i2).erase i0).erase i1,
          bornQ (aliceMulti X A hA j (cellVal hX hA (Sum.inl i2) j)) (pB1 1) = 1 / 2 := by
        intro j hj
        have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
        have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp only [cellVal, hpred2, hj1, ↓reduceIte, hdet0_0 j hj0 hj1, bornQ_I_pB1_1]
      rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul]
    rw [h0, h1, htail,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi01.symm,
          Finset.mem_erase.mpr ⟨hi12, Finset.mem_univ i1⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi02, Finset.mem_univ i0⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i2), Finset.card_univ, Fintype.card_fin]
    have h1' : 1 ≤ X := by omega
    have h2' : 1 ≤ X - 1 := by omega
    have h3' : 1 ≤ X - 1 - 1 := by omega
    rw [Nat.cast_sub h3', Nat.cast_sub h2', Nat.cast_sub h1']
    push_cast
    ring
  rw [hL1, hL2]; ring

/-- Exact violation `evalBell (facetFamilyMulti X A hX hA) (pQMulti X A B hX hA hB) = -1 / 5`. -/
theorem evalBell_pQMulti (X A B : ℕ) [NeZero X] [NeZero A] [NeZero B]
    [NeZero (settingBound X A)] (hX : 3 ≤ X) (hA : 2 ≤ A) (hB : 2 ≤ B) :
    evalBell (facetFamilyMulti X A hX hA) (pQMulti X A B hX hA hB) = -(1 : ℝ) / 5 := by
  let e := equivMulti hX hA
  have halice_sum : ∀ x : Fin X, ∑ a : Fin A, aliceMulti X A hA x a = 1 := fun x => by
    unfold aliceMulti; split_ifs
    · exact (isPOVM_padPOVM hA isPOVM_pAc).2
    · exact (isPOVM_padPOVM hA isPOVM_pAr).2
    · exact (isPOVM_padPOVM hA isPOVM_pDet0).2
  have hpad_b : ∀ (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ),
      (∑ b : PosFin B, bornQ M (padPOVM hB P b.val)) = bornQ M (P 1) :=
    fun P M => padPOVM_sum_pos hB P (fun N => bornQ M N) (bornQ_zero_right M)
  -- Rewrite `evalBell` as `1 + ∑ s : SettingMulti, contrib s`
  unfold evalBell
  have hgx0 : (∑ x : Fin X, ∑ a : PosFin A, (facetFamilyMulti X A hX hA).gx x a.val *
      ∑ b : Fin B, pQMulti X A B hX hA hB a.val b x 0) = 0 := by
    simp [facetFamilyMulti]
  rw [show (facetFamilyMulti X A hX hA).g₀ = 1 from rfl, hgx0, add_zero]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin X)))]
  rw [add_assoc, ← Finset.sum_add_distrib, ← Equiv.sum_comp e]
  -- Define the effective `b = 1` operator for each cell `s`
  let N1of : SettingMulti X A hX hA → Matrix (Fin 2) (Fin 2) ℂ
    | Sum.inl i => if i.val = 1 then 1 else if i.val = 2 then pB1 1 else 0
    | Sum.inr u => if u.val = (zeroUncovered hX hA).val then pB2 1 else 0
  have hterm : ∀ s : SettingMulti X A hX hA,
      (facetFamilyMulti X A hX hA).c (e s) *
        (∑ a : Fin A, ∑ b : PosFin B, pQMulti X A B hX hA hB a b.val 0 (e s)) +
      (∑ x : Fin X, ∑ a : PosFin A, ∑ b : PosFin B,
        (facetFamilyMulti X A hX hA).u (e s) x a.val *
          pQMulti X A B hX hA hB a.val b.val x (e s)) =
      (((fixedCoords hX hA s).card : ℝ) - 1) * bornQ 1 (N1of s)
        - ∑ j ∈ fixedCoords hX hA s, bornQ (aliceMulti X A hA j (cellVal hX hA s j)) (N1of s) := by
    intro s
    have hbob_eq : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
        (∑ b : PosFin B, bornQ M (bobMulti X A B hX hA hB (e s) b.val)) = bornQ M (N1of s) := by
      intro M
      cases s with
      | inl i =>
        simp only [bobMulti, e, Equiv.symm_apply_apply, N1of]
        split_ifs
        · exact hpad_b pDet1 M
        · exact hpad_b pB1 M
        · exact hpad_b pDet0 M
      | inr u =>
        simp only [bobMulti, e, Equiv.symm_apply_apply, N1of]
        split_ifs
        · exact hpad_b pB2 M
        · exact hpad_b pDet0 M
    have h1 : (∑ a : Fin A, ∑ b : PosFin B, pQMulti X A B hX hA hB a b.val 0 (e s)) =
        bornQ 1 (N1of s) := by
      rw [Finset.sum_comm]
      have hinner : ∀ b : PosFin B,
          (∑ a : Fin A, pQMulti X A B hX hA hB a b.val 0 (e s)) =
          bornQ 1 (bobMulti X A B hX hA hB (e s) b.val) := fun b =>
        bornQ_sum_left (halice_sum 0) _
      simp_rw [hinner]
      exact hbob_eq 1
    have h2 : ∀ x : Fin X, ∀ a : PosFin A,
        (∑ b : PosFin B, (facetFamilyMulti X A hX hA).u (e s) x a.val *
          pQMulti X A B hX hA hB a.val b.val x (e s)) =
        uMultiRaw hX hA s x a.val * bornQ (aliceMulti X A hA x a.val) (N1of s) := by
      intro x a
      rw [← Finset.mul_sum]
      simp only [facetFamilyMulti, e, Equiv.symm_apply_apply, pQMulti]
      rw [hbob_eq]
    rw [h1]
    simp_rw [h2]
    simp only [facetFamilyMulti, e, Equiv.symm_apply_apply]
    exact multi_cell_contrib hX hA s (N1of s)
  -- Cleanly rewrite the sum over `s : SettingMulti` using `hterm`
  have hsum_rewrite :
      (∑ s : SettingMulti X A hX hA,
        ((facetFamilyMulti X A hX hA).c (e s) *
          (∑ a : Fin A, ∑ b : PosFin B, pQMulti X A B hX hA hB a b.val 0 (e s)) +
         ∑ x : Fin X, ∑ a : PosFin A, ∑ b : PosFin B,
          (facetFamilyMulti X A hX hA).u (e s) x a.val *
            pQMulti X A B hX hA hB a.val b.val x (e s))) =
      ∑ s : SettingMulti X A hX hA,
        ((((fixedCoords hX hA s).card : ℝ) - 1) * bornQ 1 (N1of s)
          - ∑ j ∈ fixedCoords hX hA s, bornQ (aliceMulti X A hA j (cellVal hX hA s j)) (N1of s)) :=
    Finset.sum_congr rfl fun s _ => hterm s
  rw [hsum_rewrite, Fintype.sum_sum_type]
  let i0 : Fin X := ⟨0, by omega⟩
  let i1 : Fin X := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; exact absurd (congrArg Fin.val h) (by simp [i0, i1])
  have hdet0_0 : ∀ j : Fin X, j ≠ i0 → j ≠ i1 → aliceMulti X A hA j ⟨0, by omega⟩ = 1 := by
    intro j hj0 hj1
    have hv0 : j.val ≠ 0 := fun hv => hj0 (Fin.ext hv)
    have hv1 : j.val ≠ 1 := fun hv => hj1 (Fin.ext hv)
    simp [aliceMulti, hv0, hv1, padPOVM, pDet0]
  have hlines := evalBell_pQMulti_lines X A hX hA
  -- Evaluate the `Sum.inr` (singletons) sum: only `C₀ = zeroUncovered hX hA` is nonzero
  have hsings :
      (∑ u : UncoveredSing X A hX hA,
        ((((fixedCoords hX hA (Sum.inr u)).card : ℝ) - 1) * bornQ 1 (N1of (Sum.inr u))
          - ∑ j ∈ fixedCoords hX hA (Sum.inr u),
              bornQ (aliceMulti X A hA j (cellVal hX hA (Sum.inr u) j)) (N1of (Sum.inr u)))) =
      -(1 / 2) + 1 / 10 + 1 / 20 := by
    rw [Finset.sum_eq_single (zeroUncovered hX hA)]
    · have hN1 : N1of (Sum.inr (zeroUncovered hX hA)) = pB2 1 := by simp [N1of]
      rw [hN1, bornQ_I_pB2_1]
      have hJ : fixedCoords hX hA (Sum.inr (zeroUncovered hX hA)) = Finset.univ := rfl
      rw [hJ, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
      have h0 : bornQ (aliceMulti X A hA i0 (cellVal hX hA (Sum.inr (zeroUncovered hX hA)) i0))
        (pB2 1) =
          9 / 20 := by
        simp only [cellVal, zeroUncovered, aliceMulti, i0, ↓reduceIte, padPOVM,
          show (0 : ℕ) < 2 by omega]
        exact bornQ_pAc0_pB2_1
      have h1 : bornQ (aliceMulti X A hA i1 (cellVal hX hA (Sum.inr (zeroUncovered hX hA)) i1))
        (pB2 1) =
          2 / 5 := by
        simp only [cellVal, zeroUncovered, aliceMulti, i1, Nat.one_ne_zero, ↓reduceIte, padPOVM,
          show (0 : ℕ) < 2 by omega]
        exact bornQ_pAr0_pB2_1
      have htail :
          (∑ j ∈ (Finset.univ.erase i0).erase i1,
            bornQ (aliceMulti X A hA j (cellVal hX hA (Sum.inr (zeroUncovered hX hA)) j)) (pB2 1)) =
          (((Finset.univ.erase i0).erase i1).card : ℝ) * (1 / 2) := by
        have hall : ∀ j ∈ (Finset.univ.erase i0).erase i1,
            bornQ (aliceMulti X A hA j (cellVal hX hA (Sum.inr (zeroUncovered hX hA)) j)) (pB2 1) =
            1 / 2 := by
          intro j hj
          have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
          have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp only [cellVal, zeroUncovered, hdet0_0 j hj0 hj1, bornQ_I_pB2_1]
        rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul]
      rw [h0, h1, htail,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
      have h1' : 1 ≤ X := by omega
      have h2' : 1 ≤ X - 1 := by omega
      rw [Nat.cast_sub h2', Nat.cast_sub h1']
      push_cast
      ring
    · intro u _ hu
      have hu' : u.val ≠ (zeroUncovered hX hA).val := fun h => hu (Subtype.ext h)
      simp [N1of, hu', bornQ_zero_right]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlines, hsings]
  ring

end SharpBell

end

end Papers.bell_setting_bound
