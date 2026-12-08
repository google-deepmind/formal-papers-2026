/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.NativePerronExistence

public section

/-! # The native normalized positive right Perron vector -/

noncomputable section
open scoped BigOperators Matrix

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

/-- The primitive incidence matrix has a positive right eigenvector at the
specified Pisot root, normalized to total mass one. -/
theorem exists_native_perron_frequency (σ : Substitution) (β : ℝ)
    (hprim : IsPrimitive σ) (hPisot : IsIrreduciblePisot σ β) :
    ∃ f : Letter → ℝ, (∀ i, 0 < f i) ∧ (∑ i, f i) = 1 ∧
      ((incidence σ).map (Int.castRingHom ℝ)).mulVec f = β • f := by
  let M := (incidence σ).map (Int.castRingHom ℝ)
  obtain ⟨ℓ, hℓ⟩ := exists_native_perron_length σ β hprim hPisot
  obtain ⟨m, _, hpow⟩ := hprim
  have hM (i j : Letter) : 0 < (M ^ m) i j := by
    change 0 < (((incidence σ).map (Int.castRingHom ℝ)) ^ m) i j
    rw [← Matrix.map_pow, Matrix.map_apply]
    exact Int.cast_pos.mpr (hpow i j)
  obtain ⟨r, y, hy, he⟩ :=
    CycleComparison.exists_pos_eigenvector_of_positive_power M m hM
  have hleft : ℓ ᵥ* M = β • ℓ := by
    funext j
    exact hℓ.2 j
  have hpairPos : 0 < ℓ ⬝ᵥ y :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hℓ.1 i) (hy i)) Finset.univ_nonempty
  have hpair := Matrix.dotProduct_mulVec ℓ M y
  rw [he, hleft, dotProduct_smul, smul_dotProduct] at hpair
  have hrβ : r = β :=
    (mul_left_inj' hpairPos.ne').mp hpair
  let c := (∑ i, y i)⁻¹
  have hsum : 0 < ∑ i, y i := Finset.sum_pos (fun i _ ↦ hy i) Finset.univ_nonempty
  have hc : 0 < c := inv_pos.mpr hsum
  refine ⟨c • y, fun i ↦ mul_pos hc (hy i), ?_, ?_⟩
  · change (∑ i, c * y i) = 1
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hsum.ne'
  · change M.mulVec (c • y) = β • (c • y)
    simp only [Matrix.mulVec_smul, he, hrβ, smul_smul, mul_comm c β]


end Papers.pisot.Pisot.Native
