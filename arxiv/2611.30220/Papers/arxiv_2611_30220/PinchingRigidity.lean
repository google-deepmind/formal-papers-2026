/-
Copyright (c) 2026 the Omega Institute and Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.OrthogonalPinching
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Pure projectors and separating block signs

Ported from the Lean companion to arXiv:2611.30220v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Pinching

open Matrix Representations
open scoped BigOperators ComplexOrder MatrixOrder

variable {D X B : Type*} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]
  [Fintype B] [DecidableEq B]

/-- Multiply each block of a vector by its assigned sign. -/
@[expose] def signed (s : X → Bool) (v : X × B → ℂ) := fun k ↦ blockSign s k.1 * v k

theorem quadratic_projector (v z : D → ℂ) :
    gaussianQuadratic (projector v) (WithLp.toLp 2 z) = Complex.normSq (amplitude v z) / 2 := by
  have hact : projector v *ᵥ z = amplitude v z • v := by
    funext i
    simp only [projector, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, amplitude,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hstar : v ⬝ᵥ star z = star (amplitude v z) := by
    simp [amplitude, dotProduct, star_sum, mul_comm]
  -- In Euclidean coordinates the form is the real part of the dot product divided by two.
  change ((projector v *ᵥ z) ⬝ᵥ star z).re / 2 = _
  rw [hact, smul_dotProduct, smul_eq_mul, hstar, Complex.star_def, Complex.mul_conj]
  rfl

theorem signed_projector (s : X → Bool) (v : X × B → ℂ) :
    signUnitary s * projector v * (signUnitary s).conjTranspose = projector (signed s v) := by
  apply Matrix.ext
  intro i j
  rw [sign_conjugate_entries]
  cases hi : s i.1 <;> cases hj : s j.1 <;>
    simp [signed, projector, vecMulVec, blockSign, hi, hj]

omit [DecidableEq X] [DecidableEq B] in
theorem exists_separating_sign (v : X × B → ℂ) (i j : X × B)
    (hij : i.1 ≠ j.1) (hi : v i ≠ 0) (hj : v j ≠ 0) :
    ∃ (s : X → Bool) (d : X × B → ℂ), amplitude v d = 0 ∧ amplitude (signed s v) d ≠ 0 := by
  classical
  let s : X → Bool := fun x ↦ decide (x = i.1)
  let d : X × B → ℂ := Pi.single i (star (v i))⁻¹ - Pi.single j (star (v j))⁻¹
  have hvi : (starRingEnd ℂ) (v i) ≠ 0 := by simpa using hi
  have hvj : (starRingEnd ℂ) (v j) ≠ 0 := by simpa using hj
  have hd : amplitude v d = 0 := by
    simp [d, amplitude, dotProduct_sub, dotProduct_single, hvi, hvj]
  have hds : amplitude (signed s v) d ≠ 0 := by
    norm_num [d, amplitude, dotProduct_sub, dotProduct_single, signed, s, blockSign, hij.symm,
      hvi, hvj]
  exact ⟨s, d, hd, hds⟩

omit [DecidableEq D] in
private theorem amplitude_add_right (w z d : D → ℂ) :
    amplitude w (z + d) = amplitude w z + amplitude w d := dotProduct_add _ _ _

omit [DecidableEq D] in
private theorem amplitude_sub_smul_right (w z v : D → ℂ) (c : ℂ) :
    amplitude w (z - c • v) = amplitude w z - c * amplitude w v := by
  simp only [amplitude, dotProduct_sub, dotProduct_smul, smul_eq_mul]

omit [DecidableEq D] in
private theorem amplitude_smul_right (w v : D → ℂ) (c : ℂ) :
    amplitude w (c • v) = c * amplitude w v := dotProduct_smul _ _ _

omit [DecidableEq X] [DecidableEq B] in
theorem projector_eq_of_cross_block (v u : X × B → ℂ)
    (hv : amplitude v v = 1) (hu : amplitude u u = 1)
    (i j : X × B) (hij : i.1 ≠ j.1) (hi : v i ≠ 0) (hj : v j ≠ 0)
    (hker : ∀ z s, amplitude v z = 0 → amplitude (signed s v) z ≠ 0 → amplitude u z = 0) :
    projector u = projector v := by
  classical
  obtain ⟨s, d, hd, hds⟩ := exists_separating_sign v i j hij hi hj
  have hud := hker d s hd hds
  have hle (z : X × B → ℂ) (hz : amplitude v z = 0) : amplitude u z = 0 := by
    by_cases hsz : amplitude (signed s v) z = 0
    · have hsum := hker (z + d) s
        (by rw [amplitude_add_right, hz, hd, add_zero])
        (by simpa only [amplitude_add_right, hsz, zero_add] using hds)
      simpa only [amplitude_add_right, hud, add_zero] using hsum
    · exact hker z s hz hsz
  let c := amplitude u v
  have heval (z : X × B → ℂ) : amplitude u z = amplitude v z * c := by
    have hk : amplitude v (z - amplitude v z • v) = 0 := by
      rw [amplitude_sub_smul_right, hv, mul_one, sub_self]
    have hu' := hle _ hk
    rw [amplitude_sub_smul_right] at hu'
    exact sub_eq_zero.mp hu'
  have coeff (k : X × B) : star (u k) = star (v k) * c := by
    simpa [amplitude, dotProduct_single] using heval (Pi.single k 1)
  have coeff' (k : X × B) : u k = star c * v k := by
    simpa [mul_comm] using congrArg star (coeff k)
  have hnorm : star c * c = 1 := by
    have huu := heval u
    have huv : amplitude v u = star c := by
      have he : u = star c • v := funext coeff'
      rw [he, amplitude_smul_right, hv, mul_one]
    rw [hu, huv] at huu
    exact huu.symm
  apply Matrix.ext
  intro k l
  simp only [projector, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [coeff' k, coeff l]
  calc
    _ = (star c * c) * (v k * star (v l)) := by ring
    _ = _ := by rw [hnorm, one_mul]

omit [DecidableEq D] in
theorem projector_rank_one (v : D → ℂ) (hv : amplitude v v = 1) :
    (projector v).rank = 1 := by
  let V : Matrix D Unit ℂ := fun i _ ↦ v i
  have hleft : V.conjTranspose * V = 1 := by
    ext i j
    -- The single entry of V†V is the squared norm of its column.
    change amplitude v v = (1 : Matrix Unit Unit ℂ) i j
    simpa using hv
  have hright : V * V.conjTranspose = projector v := by
    ext i j
    -- Matrix multiplication sums over the single column of V.
    change (∑ _k : Unit, v i * star (v j)) = _
    simp [projector, vecMulVec]
  rw [← hright, Matrix.rank_self_mul_conjTranspose, ← Matrix.rank_conjTranspose_mul_self V,
    hleft, Matrix.rank_one, Fintype.card_unit]

theorem projector_eq_iff_collinear {D : Type*} [Fintype D] (u v : D → ℂ)
    (hu : amplitude u u = 1) (hv : amplitude v v = 1) :
    projector u = projector v ↔ ∃ c : ℂ, u = c • v := by
  constructor
  · intro he
    have act (w : D → ℂ) : projector w *ᵥ u = amplitude w u • w := by
      rw [projector, Matrix.vecMulVec_mulVec]
      funext i
      exact mul_comm _ _
    have h := congrArg (fun A : Matrix D D ℂ ↦ A *ᵥ u) he
    refine ⟨amplitude v u, ?_⟩
    simpa only [act, hu, one_smul] using h
  · rintro ⟨c, rfl⟩
    have hc : star c * c = 1 := by
      have h : amplitude (c • v) (c • v) = (star c * c) * amplitude v v := by
        simp only [amplitude, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          mul_assoc, mul_left_comm]
      rw [hu, hv, mul_one] at h
      exact h.symm
    ext i j
    simp only [projector, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
    rw [star_mul, show c * v i * (star (v j) * star c) =
      (star c * c) * (v i * star (v j)) by ring, hc, one_mul]

end Papers.arxiv_2611_30220.Pinching
