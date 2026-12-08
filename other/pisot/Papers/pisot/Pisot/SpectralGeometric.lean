/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.SpectralEigenspaces

public section

/-! # A common geometric decay rate for stable incidence rows

Take the maximum of one half and the moduli of the non-Perron eigenvalues.
Every eigenspace obeys the resulting geometric bound when tested by a row
annihilating the Perron line. Closure under linear combinations extends the
bound to the coordinate vectors, giving the entrywise ℓ¹ estimate.
-/

noncomputable section
open scoped BigOperators Matrix

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

private theorem stable_eigenvalue_rate (σ : Substitution) (β : ℝ)
    (hP : IsIrreduciblePisot σ β) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ z : ℂ,
      Module.End.HasEigenvalue ((incidence σ).map (Int.castRingHom ℂ)).mulVecLin z →
        z ≠ (β : ℂ) → ‖z‖ ≤ ρ := by
  classical
  let T : Module.End ℂ (Letter → ℂ) := ((incidence σ).map (Int.castRingHom ℂ)).mulVecLin
  let roots := T.finite_hasEigenvalue.toFinset.erase (β : ℂ)
  let s := insert (1 / 2 : ℝ) (roots.image norm)
  have hh : 1 / 2 ∈ s := Finset.mem_insert_self ..
  refine ⟨s.max' ⟨_, hh⟩, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (s.le_max' _ hh),
    (Finset.max'_lt_iff _ _).mpr ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hm
    · norm_num
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hne, he⟩ := Finset.mem_erase.mp hz
    have hroot := (Module.End.hasEigenvalue_iff_isRoot_charpoly T z).mp
      (T.finite_hasEigenvalue.mem_toFinset.mp he)
    rw [show T.charpoly = _ from incidence_complex_charpoly σ, Polynomial.IsRoot,
      Polynomial.eval_map_algebraMap] at hroot
    exact (hP.2.2.2 z hroot hne).2
  · intro z hz hne
    apply s.le_max'
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem norm
      (Finset.mem_erase.mpr ⟨hne, T.finite_hasEigenvalue.mem_toFinset.mpr hz⟩))

private def geometricRowOrbit (T : Module.End ℂ (Letter → ℂ)) (L : (Letter → ℂ) →ₗ[ℂ] ℂ)
    (ρ : ℝ) : Submodule ℂ (Letter → ℂ) where
  carrier := {v | ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖L ((T ^ n) v)‖ ≤ C * ρ ^ n}
  zero_mem' := ⟨0, le_rfl, fun _ ↦ by simp⟩
  add_mem' := by
    rintro v w ⟨C, hC, hv⟩ ⟨D, hD, hw⟩
    refine ⟨C + D, add_nonneg hC hD, fun n ↦ ?_⟩
    rw [map_add, map_add, add_mul]
    exact (norm_add_le ..).trans (add_le_add (hv n) (hw n))
  smul_mem' := by
    rintro a v ⟨C, hC, hv⟩
    refine ⟨‖a‖ * C, mul_nonneg (norm_nonneg _) hC, fun n ↦ ?_⟩
    rw [map_smul, map_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hv n) (norm_nonneg _)

/-- One rate works for all stable rows of the native matrix; only the
constant in the bound depends on the row. -/
theorem native_stable_row_geometric_rate (σ : Substitution) (β : ℝ)
    (hP : IsIrreduciblePisot σ β) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (f q : Letter → ℝ), f ≠ 0 →
      ((incidence σ).map (Int.castRingHom ℝ)).mulVec f = β • f → q ⬝ᵥ f = 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
        (∑ i, |(q ᵥ* ((incidence σ).map (Int.castRingHom ℝ)) ^ n) i|) ≤ C * ρ ^ n := by
  obtain ⟨ρ, hpos, hlt, hρ⟩ := stable_eigenvalue_rate σ β hP
  refine ⟨ρ, hpos, hlt, ?_⟩
  intro f q hf0 hf hq
  let A := (incidence σ).map (Int.castRingHom ℝ)
  let B := (incidence σ).map (Int.castRingHom ℂ)
  let T : Module.End ℂ (Letter → ℂ) := B.mulVecLin
  let L := dotProductBilin ℂ ℂ (fun i ↦ (q i : ℂ))
  let u := fun i ↦ (f i : ℂ)
  have hu0 : u ≠ 0 := fun h ↦ hf0 (funext fun i ↦ Complex.ofReal_injective (congrFun h i))
  have hu : u ∈ T.eigenspace (β : ℂ) := by
    apply Module.End.mem_eigenspace_iff.mpr
    funext i
    simpa [u, T, B, Matrix.mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hf i)
  have hLu : L u = 0 := by simpa [L, u, dotProduct] using congrArg Complex.ofReal hq
  let S := geometricRowOrbit T L ρ
  have hle : (⨆ z : ℂ, T.eigenspace z) ≤ S := by
    refine iSup_le fun z w hw ↦ ?_
    by_cases hw0 : w = 0
    · exact hw0 ▸ S.zero_mem
    have he : T.HasEigenvector z w := ⟨hw, hw0⟩
    by_cases hz : z = (β : ℂ)
    · subst z
      obtain ⟨a, ha⟩ := incidence_eigenspace_exists_smul σ β hP _ hu hu0 hw
      refine ⟨0, le_rfl, fun n ↦ ?_⟩
      rw [he.pow_apply]
      simp [← ha, hLu]
    · refine ⟨‖L w‖, norm_nonneg _, fun n ↦ ?_⟩
      rw [he.pow_apply, map_smul, norm_smul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (hρ z (Module.End.hasEigenvalue_of_hasEigenvector he) hz) n) (norm_nonneg _)
  rw [show (⨆ z : ℂ, T.eigenspace z) = ⊤ from incidence_iSup_eigenspace_eq_top σ β hP] at hle
  have hBA : A.map Complex.ofRealHom = B := by ext i j; simp [A, B]
  have hb (i : Letter) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |(q ᵥ* A ^ n) i| ≤ C * ρ ^ n := by
    obtain ⟨C, hC, hbound⟩ := hle (Submodule.mem_top : Pi.single i (1 : ℂ) ∈ ⊤)
    refine ⟨C, hC, fun n ↦ ?_⟩
    have hcoord : L ((T ^ n) (Pi.single i 1)) = ((q ᵥ* A ^ n) i : ℂ) := by
      change L ((B.toLin' ^ n) (Pi.single i 1)) = _
      rw [← Matrix.toLin'_pow]
      change (fun j ↦ (q j : ℂ)) ⬝ᵥ ((B ^ n).mulVec (Pi.single i 1)) = _
      rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one, ← hBA, ← Matrix.map_pow]
      exact (Complex.ofRealHom.map_vecMul (A ^ n) q i).symm
    simpa only [hcoord, Complex.norm_real, Real.norm_eq_abs] using hbound n
  choose C hC hb using hb
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ ↦ hC i), fun n ↦ ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ hb i n


end Papers.pisot.Pisot.Native
