/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.CalibratedConcavity
public import Papers.arxiv_2611_30220.ErrorCurveMonotonicity

/-!
# The strictly increasing calibrated curve

Section 6.3 defines the calibration for each fixed ancillary state. Reindexing
preserves the functional. Averaging over permutations then identifies the maximum,
and strict concavity gives strict increase up to the uniform endpoint.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Ancilla

open Matrix Set MeasureTheory Representations ClassicalCurve
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

variable {I X C : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype C] [DecidableEq C]

theorem reindex_subentropy {D F : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    (M : Matrix D D ℂ) (e : F ≃ D) :
    matrixSubentropy (M.submatrix e e) = matrixSubentropy M := by
  unfold matrixSubentropy subentropyKernel
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  have h : 1 + (t⁻¹ : ℝ) • M.submatrix e e = (1 + (t⁻¹ : ℝ) • M).submatrix e e := by
    simp [Matrix.submatrix_add, Matrix.submatrix_smul, Matrix.submatrix_one_equiv]
  dsimp only
  rw [h, Matrix.det_submatrix_equiv_self]

/-- Relabeling the classical coordinates leaves the calibrated subentropy unchanged. -/
theorem calibratedSubentropy_reindex (ν : Matrix C C ℂ) (p : X → ℝ) (e : I ≃ X) :
    calibratedSubentropy ν (p ∘ e) = calibratedSubentropy ν p := by
  let E := e.prodCongr (Equiv.refl C)
  have h : (diagonal (fun i ↦ ((p ∘ e) i : ℂ)) ⊗ₖ ν) =
      ((diagonal (fun x ↦ (p x : ℂ))) ⊗ₖ ν).submatrix E E := by
    ext ⟨i,c⟩ ⟨j,d⟩
    change diagonal (fun i ↦ (p (e i) : ℂ)) i j * ν c d =
      diagonal (fun x ↦ (p x : ℂ)) (e i) (e j) * ν c d
    by_cases hij : i = j
    · subst j
      simp
    · simp [diagonal_apply_ne _ hij, diagonal_apply_ne _ (e.injective.ne hij)]
  rw [calibratedSubentropy, calibratedSubentropy, h, reindex_subentropy]

/-- The calibrated curve for `m + 2` labels, with mass `1 - u` on the selected label. -/
@[expose] def calibratedPhi (ν : Matrix C C ℂ) (m : ℕ) (u : ℝ) : ℝ :=
  calibratedSubentropy ν (extremalVector m u)

private theorem coordinate_bound (ν : Matrix C C ℂ)
    (hν : ν.PosSemidef) (ht : ν.trace = 1) (m : ℕ)
    (p : Option (Fin (m + 1)) → ℝ)
    (hp : p ∈ Set.range (simplexCoordinates (Option (Fin (m + 1))))) :
    calibratedSubentropy ν p ≤ calibratedPhi ν m (1 - p none) := by
  have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hw : ∑ _j : Fin (m + 1), ((m + 1 : ℕ) : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hm
  have h := ((calibratedSubentropy_strictConcave ν hν ht).concaveOn).le_map_sum (t := Finset.univ)
    (w := fun _ : Fin (m + 1) ↦ ((m + 1 : ℕ) : ℝ)⁻¹) (p := fun j ↦ p ∘ tailShift m j)
    (fun _ _ ↦ by positivity) hw (fun j _ ↦ simplex_reindex p hp (tailShift m j))
  rw [average_tail_shifts m p hp] at h
  simp only [calibratedSubentropy_reindex, smul_eq_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  simpa only [mul_inv_cancel_left₀ hm, calibratedPhi] using h

/-- At fixed mass on any selected label, equal remaining masses maximize `f_ν`. -/
theorem calibrated_coordinate_bound_finite (ν : Matrix C C ℂ)
    (hν : ν.PosSemidef) (ht : ν.trace = 1) (m : ℕ)
    (hn : Fintype.card X = m + 2) (p : X → ℝ) (hp : p ∈ Set.range (simplexCoordinates X)) (i : X) :
    calibratedSubentropy ν p ≤ calibratedPhi ν m (1 - p i) := by
  let e : Option (Fin (m + 1)) ≃ X := Fintype.equivOfCardEq (by simp [hn, Nat.add_assoc])
  let r := (Equiv.swap none (e.symm i)).trans e
  have h := coordinate_bound ν hν ht m (p ∘ r) (simplex_reindex p hp r)
  rw [calibratedSubentropy_reindex ν p r] at h
  simpa [r] using h

/-- Distinct parameters give distinct masses on the selected label, so restriction to the
extremal family preserves strict concavity. -/
theorem calibratedPhi_strictConcave (ν : Matrix C C ℂ)
    (hν : ν.PosSemidef) (ht : ν.trace = 1) (m : ℕ) :
    StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (calibratedPhi ν m) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro u hu v hv huv a b ha hb hab
  have hne : extremalVector m u ≠ extremalVector m v := by
    intro he
    have hn := congrFun he none
    simp only [extremalVector] at hn
    exact huv (by linarith)
  have h := (calibratedSubentropy_strictConcave ν hν ht).2
    (extremal_probability m hu) (extremal_probability m hv) hne ha hb hab
  simpa only [calibratedPhi, smul_eq_mul, ← extremal_affine m u v a b hab] using h

private theorem calibrated_fin_le_uniform (ν : Matrix C C ℂ)
    (hν : ν.PosSemidef) (ht : ν.trace = 1) (k : ℕ) (p : Fin (k + 1) → ℝ)
    (hp : p ∈ Set.range (simplexCoordinates (Fin (k + 1)))) :
    calibratedSubentropy ν p ≤
      calibratedSubentropy ν (fun _ : Fin (k + 1) ↦ (1 : ℝ) / (k + 1 : ℕ)) := by
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hw : ∑ _j : Fin (k + 1), ((k + 1 : ℕ) : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hk
  have havg : (∑ j : Fin (k + 1), ((k + 1 : ℕ) : ℝ)⁻¹ • (p ∘ Equiv.addRight j)) =
      fun _ : Fin (k + 1) ↦ (1 : ℝ) / (k + 1 : ℕ) := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      Equiv.coe_addRight, ← Finset.mul_sum]
    have hsum := Equiv.sum_comp (Equiv.addLeft i) p
    simp only [Equiv.coe_addLeft] at hsum
    rw [hsum, (mem_simplexWeights.mp hp).2]
    simp [one_div]
  have h := (calibratedSubentropy_strictConcave ν hν ht).concaveOn.le_map_sum (t := Finset.univ)
    (w := fun _ : Fin (k + 1) ↦ ((k + 1 : ℕ) : ℝ)⁻¹) (p := fun j ↦ p ∘ Equiv.addRight j)
    (fun _ _ ↦ by positivity) hw (fun j _ ↦ simplex_reindex p hp (Equiv.addRight j))
  rw [havg] at h
  simp only [calibratedSubentropy_reindex, smul_eq_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel_left₀ hk] at h
  exact h

/-- Averaging the label permutations gives the uniform prior at error `1 − 1/n`. -/
theorem calibratedPhi_le_uniform_max (ν : Matrix C C ℂ)
    (hν : ν.PosSemidef) (ht : ν.trace = 1) (m : ℕ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : calibratedPhi ν m u ≤ calibratedPhi ν m (uniformError m) := by
  let e : Fin (m + 2) ≃ Option (Fin (m + 1)) := Fintype.equivOfCardEq (by simp [Nat.add_assoc])
  let p := extremalVector m u
  have h := calibrated_fin_le_uniform ν hν ht (m + 1) (p ∘ e)
    (simplex_reindex p (extremal_probability m hu) e)
  rw [calibratedSubentropy_reindex ν p e] at h
  have he := calibratedSubentropy_reindex ν
    (fun _ : Option (Fin (m + 1)) ↦ (1 : ℝ) / (m + 2 : ℕ)) e
  simpa only [calibratedPhi, extremal_uniform] using h.trans_eq he

/-- The uniform prior is the unique maximizer along the entire calibrated curve. -/
theorem calibratedPhi_lt_uniform_max (ν : Matrix C C ℂ)
    (hν : ν.PosSemidef) (ht : ν.trace = 1) (m : ℕ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hne : u ≠ uniformError m) :
    calibratedPhi ν m u < calibratedPhi ν m (uniformError m) := by
  have hmax : IsMaxOn (calibratedPhi ν m) (Icc (0 : ℝ) 1) (uniformError m) :=
    fun _ hv ↦ calibratedPhi_le_uniform_max ν hν ht m hv
  apply lt_of_le_of_ne (hmax hu)
  intro heq
  have hmu : IsMaxOn (calibratedPhi ν m) (Icc (0 : ℝ) 1) u :=
    fun _ hv ↦ (hmax hv).trans_eq heq.symm
  exact hne ((calibratedPhi_strictConcave ν hν ht m).eq_of_isMaxOn hmu hmax hu (uniformError_mem m))

/-- Proposition 25: the calibrated curve is strictly increasing on the closed error interval. -/
theorem calibratedPhi_strictMono (ν : Matrix C C ℂ)
    (hν : ν.PosSemidef) (ht : ν.trace = 1) (m : ℕ) :
    StrictMonoOn (calibratedPhi ν m) (Icc 0 (uniformError m)) := by
  intro u hu v hv huv
  have hue := huv.trans_le hv.2
  have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (uniformError_mem m).2⟩
  rcases hv.2.lt_or_eq with hve | rfl
  · have hseg : v ∈ openSegment ℝ u (uniformError m) := Ioo_subset_openSegment ⟨huv, hve⟩
    have h := (calibratedPhi_strictConcave ν hν ht m).lt_on_openSegment hu01 (uniformError_mem m)
      hue.ne hseg
    simpa only [min_eq_left (calibratedPhi_le_uniform_max ν hν ht m hu01)] using h
  · exact calibratedPhi_lt_uniform_max ν hν ht m hu01 hue.ne

end Papers.arxiv_2611_30220.Ancilla
