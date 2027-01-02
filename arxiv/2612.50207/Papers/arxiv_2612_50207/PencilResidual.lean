/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OrderedPencil
import Mathlib.Tactic

/-! # Residual bounds for a generalized eigenvector

In a B-orthonormal eigenbasis the residual has squared dual norm
∑ⱼ (dⱼ − t)² cⱼ². Separating t from the other roots therefore controls the
component off a chosen eigenvector. A separate term accounts for its length.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix
variable {d : Type*} [Fintype d]
local notation "N" => Fintype.card d

/-- Residual of a proposed eigenpair (t,v) in the pencil C − tB. -/
noncomputable def pencilResidual (C B : Matrix d d ℝ) (t : ℝ) (v : d → ℝ) : d → ℝ :=
  (C - t • B) *ᵥ v

namespace OrderedPencilBasis
variable {C B : Matrix d d ℝ} (F : OrderedPencilBasis C B)

private theorem energy_sum (a : Fin N → ℝ) :
    let v := ∑ j, a j • F.basis j
    v ⬝ᵥ (B *ᵥ v) = ∑ j, (a j)^2 := by
  simp [mulVec_sum, mulVec_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
    dotProduct_smul, F.orth, mul_ite, sq]

private theorem energy_repr (v : d → ℝ) :
    v ⬝ᵥ (B *ᵥ v) = ∑ j, (F.basis.repr v j)^2 := by
  simpa only [F.basis.sum_repr] using F.energy_sum (F.basis.repr v)

private theorem energy_sub_basis (v : d → ℝ) (k : Fin N) (s : ℝ) :
    let z := v - s • F.basis k
    z ⬝ᵥ (B *ᵥ z) = (F.basis.repr v k - s)^2 +
      ∑ j ∈ Finset.univ.erase k, (F.basis.repr v j)^2 := by
  intro z
  rw [F.energy_repr, ← Finset.sum_erase_add _ _ (Finset.mem_univ k), add_comm]
  congr 1
  · simp [z]
  · apply Finset.sum_congr rfl
    intro j hj
    have h := Finset.ne_of_mem_erase hj
    simp [z, h.symm]

variable [DecidableEq d]

/-- Exact squared B⁻¹-norm of the residual in generalized eigenvector coordinates. -/
theorem residual_energy_eq (t : ℝ) (v : d → ℝ) :
    let r := pencilResidual C B t v
    r ⬝ᵥ (B⁻¹ *ᵥ r) = ∑ j, ((F.root j - t) * F.basis.repr v j)^2 := by
  intro r
  let c := F.basis.repr v
  let a := fun j ↦ (F.root j - t) * c j
  let z := ∑ j, a j • F.basis j
  have hz : B *ᵥ z = r := by
    calc
      B *ᵥ z = (C - t • B) *ᵥ (∑ j, c j • F.basis j) := by
        simp only [z, a, sub_mulVec, smul_mulVec, mulVec_sum, mulVec_smul, F.eigen,
          smul_smul, ← sub_smul]
        apply Finset.sum_congr rfl
        intro j _
        congr 1
        ring
      _ = r := by rw [show (∑ j, c j • F.basis j) = v from F.basis.sum_repr v]; rfl
  have hinv := B.isUnit_iff_isUnit_det.mp F.metric_pos.isUnit
  rw [← hz, mulVec_mulVec, nonsing_inv_mul _ hinv, one_mulVec, dotProduct_comm]
  exact F.energy_sum a

/-- The squared B-norm of the component off the kth eigenvector is bounded by
the squared B⁻¹-norm of the residual divided by the squared separation. -/
theorem off_direction_energy_le_residual (k : Fin N) (v : d → ℝ) (t Δ : ℝ)
    (hΔ : 0 < Δ) (hsep : ∀ j ≠ k, Δ ≤ |F.root j - t|) :
    let z := v - (F.basis.repr v k) • F.basis k
    let r := pencilResidual C B t v
    z ⬝ᵥ (B *ᵥ z) ≤ (r ⬝ᵥ (B⁻¹ *ᵥ r)) / Δ^2 := by
  intro z r
  rw [le_div_iff₀ (sq_pos_of_pos hΔ), F.energy_sub_basis, sub_self, zero_pow (by decide : 2 ≠ 0),
    zero_add, Finset.sum_mul, F.residual_energy_eq]
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase k, ((F.root j - t) * F.basis.repr v j)^2 := by
      apply Finset.sum_le_sum
      intro j hj
      have h := pow_le_pow_left₀ hΔ.le (hsep j (Finset.ne_of_mem_erase hj)) 2
      rw [sq_abs] at h
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun j _ _ ↦ sq_nonneg _)

private theorem scalar_sign_bound (a e η : ℝ) (he : 0 ≤ e) (hη : 0 ≤ η)
    (hn : a^2 + e = 1 + η) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (a-s)^2 + e ≤ 2*e + (η/2)^2 := by
  have h : (|a|-1)^2 ≤ e + (η/2)^2 := by
    by_cases ha : |a| ≤ 1
    · nlinarith only [sq_abs a, hn, hη, mul_nonneg (abs_nonneg a) (sub_nonneg.mpr ha),
        sq_nonneg (η/2)]
    · have hle : |a|-1 ≤ η/2 := by nlinarith only [sq_abs a, hn, he, sq_nonneg (|a|-1)]
      have hs := pow_le_pow_left₀ (sub_nonneg.mpr (le_of_not_ge ha)) hle 2
      linarith only [hs, he]
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha] at h
    exact ⟨1, Or.inl rfl, by linarith only [h]⟩
  · rw [abs_of_neg (lt_of_not_ge ha)] at h
    exact ⟨-1, Or.inr rfl, by nlinarith only [h]⟩

/-- Distance to a signed eigenvector for a candidate of squared B-length 1+η.
The normalization error η contributes only quadratically to the squared distance. -/
theorem exists_sign_energy_le_residual (k : Fin N) (v : d → ℝ) {t Δ η : ℝ}
    (hΔ : 0 < Δ) (hsep : ∀ j ≠ k, Δ ≤ |F.root j - t|)
    (hη : 0 ≤ η) (hn : v ⬝ᵥ (B *ᵥ v) = 1 + η) :
    let r := pencilResidual C B t v
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      let z := v - s • F.basis k
      z ⬝ᵥ (B *ᵥ z) ≤ 2 * ((r ⬝ᵥ (B⁻¹ *ᵥ r)) / Δ^2) + (η/2)^2 := by
  let e := ∑ j ∈ Finset.univ.erase k, (F.basis.repr v j)^2
  have hn' : (F.basis.repr v k)^2 + e = 1 + η := by
    rw [F.energy_repr, ← Finset.sum_erase_add _ _ (Finset.mem_univ k)] at hn
    rwa [add_comm]
  obtain ⟨s, hs, h⟩ := scalar_sign_bound _ e η (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hη hn'
  have ho := F.off_direction_energy_le_residual k v t Δ hΔ hsep
  dsimp only at ho ⊢
  rw [F.energy_sub_basis, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add] at ho
  refine ⟨s, hs, ?_⟩
  rw [F.energy_sub_basis]
  dsimp only [e] at h
  linarith only [h, ho]

end OrderedPencilBasis
end Papers.arxiv_2612_50207
