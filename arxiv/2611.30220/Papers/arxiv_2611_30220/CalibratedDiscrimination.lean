/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.CalibratedPosterior
public import Papers.arxiv_2611_30220.AncillaGuessing
public import Papers.arxiv_2611_30220.SharpGuessingEquality

/-! # The calibrated error bound and its attaining ensembles (Proposition 25) -/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Ancilla

open Matrix Set ClassicalCurve Measurement Pinching Quadratic Representations
open scoped BigOperators MatrixOrder ComplexOrder Kronecker

variable {X B C Y : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype Y]

private theorem calibrated_map_bound (ν : Matrix C C ℂ) (hν : ν.PosSemidef)
    (ht : ν.trace = 1) (m : ℕ) (hn : Fintype.card X = m + 2) (p : X → ℝ)
    (hp : p ∈ Set.range (simplexCoordinates X)) :
    calibratedSubentropy ν p ≤ calibratedPhi ν m (mapError p) := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  have hmax : IsGreatest (range p) (p i) := by
    refine ⟨⟨i, rfl⟩, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hi j (Finset.mem_univ j)
  rw [mapError, hmax.csSup_eq]
  exact calibrated_coordinate_bound_finite ν hν ht m hn p hp i

open scoped Classical in
/-- For every finite POVM the average calibrated subentropy of its posteriors is bounded
by the calibrated curve at its MAP decision error. -/
theorem calibrated_posterior_curve (ν : Matrix C C ℂ) (hν : ν.PosSemidef) (htν : ν.trace = 1)
    (m : ℕ) (hn : Fintype.card X = m + 2) (A : X → Matrix B B ℂ)
    (hA : ∀ x, (A x).PosSemidef) (ht : (∑ x, A x).trace = 1)
    (F : Y → Matrix B B ℂ) (hF : QuantumCounterexample.IsPOVM F) :
    (∑ y ∈ Finset.univ.filter (fun y ↦ 0 < outcome A (F y)),
      outcome A (F y) * calibratedSubentropy ν (posterior A (F y))) ≤
      calibratedPhi ν m (∑ y ∈ Finset.univ.filter (fun y ↦ 0 < outcome A (F y)),
        outcome A (F y) * mapError (posterior A (F y))) := by
  let q y := outcome A (F y)
  let b y := posterior A (F y)
  let S := Finset.univ.filter (fun y ↦ 0 < q y)
  have hG y := (hF.1 y).conjTranspose_mul_mul_same (rowRoot A)
  have hq y : 0 ≤ q y := by
    rw [show q y = _ from (mass_effect A hA (F y)).symm]
    exact mass_nonneg _ (hG y)
  have hs : ∑ y ∈ S, q y = 1 :=
    (Finset.sum_filter_of_ne (fun y _ hy ↦ lt_of_le_of_ne (hq y) (Ne.symm hy))).trans
      (sum_outcomes A ht F hF)
  have hb y (hy : y ∈ S) : b y ∈ Set.range (simplexCoordinates X) := by
    apply mem_simplexWeights.mpr
    rw [show b y = _ from (posterior_effect A hA (F y)).symm]
    apply labelPosterior_probability (effectGram A (F y)) (hG y)
    rw [mass_effect A hA]
    exact (Finset.mem_filter.mp hy).2
  calc
    _ ≤ ∑ y ∈ S, q y * calibratedPhi ν m (mapError (b y)) :=
      Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left
        (calibrated_map_bound ν hν htν m hn (b y) (hb y hy)) (hq y)
    _ ≤ _ := (calibratedPhi_strictConcave ν hν htν m).concaveOn.le_map_sum
      (fun y _ ↦ hq y) hs (fun y hy ↦ (classical_error_bound m hn _ (hb y hy)).2)

/-- At an optimal measurement the calibrated bound uses the actual guessing error. -/
theorem calibrated_optimal_bound (ν : Matrix C C ℂ) (hν : ν.PosSemidef) (htν : ν.trace = 1)
    (m : ℕ) (hn : Fintype.card X = m + 2) (A : X → Matrix B B ℂ)
    (hA : ∀ x, (A x).PosSemidef) (ht : (∑ x, A x).trace = 1) :
    0 ≤ conditionalQ (fun x ↦ A x ⊗ₖ ν) ∧
      conditionalQ (fun x ↦ A x ⊗ₖ ν) ≤ calibratedPhi ν m (1 - guessingProbability A) := by
  have hx : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨F, hF, hopt⟩ := exists_optimal (Classical.choice hx) A
  have h := ancilla_measurement_posterior_comparison A hA ht ν hν htν F hF
  have hu := calibrated_posterior_curve ν hν htν m hn A hA ht F hF
  rw [optimal_posterior_error A hA ht F hF hopt] at hu
  exact ⟨h.1, h.2.trans hu⟩

/-- The common pure signal drops out of both terms in conditional subentropy. -/
theorem conditional_product_identical_pure (ν : Matrix C C ℂ) (hν : ν.PosSemidef)
    (p : X → ℝ) (hp : p ∈ Set.range (simplexCoordinates X)) (v : B → ℂ) (hv : amplitude v v = 1) :
    conditionalQ (fun x ↦ ((p x) • projector v) ⊗ₖ ν) = calibratedSubentropy ν p := by
  let T := (diagonal fun x ↦ (p x : ℂ)) ⊗ₖ ν
  have hT : T.PosSemidef := (diagonal_density hp).1.kronecker hν
  let e := ((Equiv.prodAssoc X B C).symm.trans ((Equiv.prodComm X B).prodCongr
    (Equiv.refl C))).trans (Equiv.prodAssoc B X C)
  have hj : jointState (fun x ↦ ((p x) • projector v) ⊗ₖ ν) =
      (projector v ⊗ₖ T).submatrix e e := by
    ext ⟨x,b,c⟩ ⟨y,d,k⟩
    change (if x = y then (p x • projector v) b d * ν c k else 0) =
      projector v b d * ((diagonal fun i ↦ (p i : ℂ)) x y * ν c k)
    by_cases h : x = y
    · subst y
      simp only [ite_true, Matrix.smul_apply, Complex.real_smul, Matrix.diagonal_apply_eq]
      ring
    · simp [h]
  have hm : (∑ x, ((p x) • projector v) ⊗ₖ ν) = projector v ⊗ₖ ν := by
    simp only [Matrix.smul_kronecker, ← Finset.sum_smul, (mem_simplexWeights.mp hp).2, one_smul]
  rw [conditionalQ, hj, hm, reindex_subentropy, pure_tensor_subentropy T hT v hv,
    pure_tensor_subentropy ν hν v hv]
  rfl

/-- Every admissible error is attained in every positive signal dimension, by identical
pure signals with one distinguished prior and equal remaining priors. -/
theorem calibrated_curve_attainable [Nonempty B] (ν : Matrix C C ℂ) (hν : ν.PosSemidef)
    (m : ℕ) (hn : Fintype.card X = m + 2) (r : ℝ) (hr : r ∈ Icc 0 (uniformError m)) :
    ∃ (f : X ≃ Option (Fin (m + 1))) (v : B → ℂ), amplitude v v = 1 ∧
      let p := extremalVector m r ∘ f
      p ∈ Set.range (simplexCoordinates X) ∧
      1 - guessingProbability (signalBlocks p (fun _ ↦ projector v)) = r ∧
      conditionalQ (fun x ↦ (p x • projector v) ⊗ₖ ν) = calibratedPhi ν m r := by
  classical
  let f : X ≃ Option (Fin (m + 1)) := Fintype.equivOfCardEq (by simp [hn, Nat.add_assoc])
  let p := extremalVector m r ∘ f
  have hp := simplex_reindex _ (extremal_probability_admissible m hr) f
  let b₀ : B := Classical.arbitrary B
  let v (b : B) : ℂ := if b = b₀ then 1 else 0
  have hv : amplitude v v = 1 := by simp [amplitude, dotProduct, v]
  obtain ⟨hP, ht⟩ := projector_density v hv
  refine ⟨f, v, hv, hp, ?_, ?_⟩
  · have hmax (x : X) : p x ≤ p (f.symm none) := by
      simpa only [p, Function.comp_apply, Equiv.apply_symm_apply] using
        extremal_none_largest m hr (f x)
    rw [guessing_identical p _ hP ht (f.symm none) hmax]
    simp [p, extremalVector]
  · exact (conditional_product_identical_pure ν hν p hp v hv).trans
      (calibratedSubentropy_reindex ν _ f)

end Papers.arxiv_2611_30220.Ancilla
