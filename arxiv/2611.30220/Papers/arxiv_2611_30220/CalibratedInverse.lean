/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.CalibratedDiscrimination

/-! # The calibrated inverse for every fixed ancillary density (Proposition 25) -/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Ancilla

open Matrix Set ClassicalCurve Measurement Pinching Quadratic Representations
open scoped BigOperators MatrixOrder ComplexOrder Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Continuity on the closed interval includes priors with zero entries and singular ancillas. -/
theorem calibratedPhi_continuousOn (ν : Matrix C C ℂ) (hν : ν.PosSemidef) (htν : ν.trace = 1)
    (m : ℕ) :
    ContinuousOn (calibratedPhi ν m) (Icc (0 : ℝ) 1) := by
  let D (u : ℝ) := (diagonal fun i ↦ (extremalVector m u i : ℂ)) ⊗ₖ ν
  have hD : Continuous D := by
    apply continuous_pi
    rintro ⟨i, c⟩
    apply continuous_pi
    rintro ⟨j, d⟩
    change Continuous (fun u ↦ (diagonal fun x ↦ (extremalVector m u x : ℂ)) i j *
      ν c d)
    by_cases hij : i = j
    · subst j
      simp only [diagonal_apply_eq]
      cases i <;> simp only [extremalVector] <;> fun_prop
    · simp only [diagonal_apply_ne _ hij, zero_mul]
      exact continuous_const
  have hmaps : MapsTo D (Icc (0 : ℝ) 1) {A | A.PosSemidef ∧ A.trace = 1} := by
    intro u hu
    have hd := diagonal_density (extremal_probability m hu)
    exact ⟨hd.1.kronecker hν, (trace_kronecker _ _).trans
      (by rw [hd.2, htν, mul_one])⟩
  exact (continuousOn_matrixSubentropy.comp hD.continuousOn hmaps).sub continuousOn_const

/-- At zero error the label state is a pure point mass, even if the ancilla is mixed. -/
theorem calibratedPhi_zero (ν : Matrix C C ℂ) (hν : ν.PosSemidef) (m : ℕ) :
    calibratedPhi ν m 0 = 0 := by
  let v (i : Option (Fin (m + 1))) : ℂ := if i = none then 1 else 0
  have hv : amplitude v v = 1 := by simp [amplitude, dotProduct, v]
  have hd : diagonal (fun i ↦ (extremalVector m 0 i : ℂ)) = projector v := by
    ext i j
    cases i <;> cases j <;> simp [projector, vecMulVec, v, Matrix.diagonal, extremalVector]
  rw [calibratedPhi, calibratedSubentropy, hd, pure_tensor_subentropy ν hν v hv, sub_self]

/-- The closed interval of subentropy values attained by the calibrated error curve. -/
@[expose] def calibratedCurveRange (ν : Matrix C C ℂ) (m : ℕ) : Set ℝ :=
  Icc 0 (calibratedPhi ν m (uniformError m))

/-- The calibrated curve maps the admissible error interval bijectively onto its full range. -/
theorem calibratedPhi_bijOn (ν : Matrix C C ℂ) (hν : ν.PosSemidef) (htν : ν.trace = 1)
    (m : ℕ) :
    BijOn (calibratedPhi ν m) (Icc 0 (uniformError m)) (calibratedCurveRange ν m) := by
  have hmono := calibratedPhi_strictMono ν hν htν m
  have h0 : (0 : ℝ) ∈ Icc 0 (uniformError m) := ⟨le_rfl, (uniformError_mem m).1⟩
  have hmax : uniformError m ∈ Icc 0 (uniformError m) := ⟨(uniformError_mem m).1, le_rfl⟩
  refine ⟨?_, hmono.injOn, ?_⟩
  · intro e he
    have h := hmono.monotoneOn h0 he he.1
    rw [calibratedPhi_zero ν hν] at h
    exact ⟨h, hmono.monotoneOn he hmax he.2⟩
  · have hsub : Icc 0 (uniformError m) ⊆ Icc (0 : ℝ) 1 :=
      fun _ he ↦ ⟨he.1, he.2.trans (uniformError_mem m).2⟩
    simpa only [calibratedCurveRange, calibratedPhi_zero ν hν] using
      ((calibratedPhi_continuousOn ν hν htν m).mono hsub).surjOn_Icc h0 hmax

/-- The inverse at any subentropy value in the closed range of the calibrated curve. -/
@[expose] def calibratedPhiInverse (ν : Matrix C C ℂ) (hν : ν.PosSemidef) (htν : ν.trace = 1)
    (m : ℕ) (q : ℝ)
    (hq : q ∈ calibratedCurveRange ν m) : ℝ :=
  Classical.choose ((calibratedPhi_bijOn ν hν htν m).surjOn hq)

/-- The inverse returns an admissible error whose image is exactly the supplied value. -/
theorem calibratedPhiInverse_spec (ν : Matrix C C ℂ) (hν : ν.PosSemidef) (htν : ν.trace = 1)
    (m : ℕ) (q : ℝ)
    (hq : q ∈ calibratedCurveRange ν m) :
    calibratedPhiInverse ν hν htν m q hq ∈ Icc 0 (uniformError m) ∧
      calibratedPhi ν m (calibratedPhiInverse ν hν htν m q hq) = q :=
  Classical.choose_spec ((calibratedPhi_bijOn ν hν htν m).surjOn hq)

/-- Inverting the value at any admissible error recovers that error, including the endpoints. -/
theorem calibratedPhiInverse_phi (ν : Matrix C C ℂ) (hν : ν.PosSemidef) (htν : ν.trace = 1)
    (m : ℕ) (e : ℝ)
    (he : e ∈ Icc 0 (uniformError m)) :
    calibratedPhiInverse ν hν htν m (calibratedPhi ν m e)
      ((calibratedPhi_bijOn ν hν htν m).mapsTo he) = e := by
  obtain ⟨hmem, hval⟩ := calibratedPhiInverse_spec ν hν htν m _
    ((calibratedPhi_bijOn ν hν htν m).mapsTo he)
  exact (calibratedPhi_strictMono ν hν htν m).injOn hmem he hval

/-- Comparing an inverse value to an admissible error is equivalent to comparing curve values. -/
theorem calibratedPhiInverse_le_iff (ν : Matrix C C ℂ) (hν : ν.PosSemidef) (htν : ν.trace = 1)
    (m : ℕ) {q e : ℝ}
    (hq : q ∈ calibratedCurveRange ν m) (he : e ∈ Icc 0 (uniformError m)) :
    calibratedPhiInverse ν hν htν m q hq ≤ e ↔ q ≤ calibratedPhi ν m e := by
  obtain ⟨hmem, hval⟩ := calibratedPhiInverse_spec ν hν htν m q hq
  have h := ((calibratedPhi_strictMono ν hν htν m).le_iff_le hmem he).symm
  rwa [hval] at h

variable {X B : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

/-- At the actual conditional subentropy, the calibrated inverse is defined and is a
lower bound on the original optimal guessing error. -/
theorem ancilla_inverse_discrimination_bound (ν : Matrix C C ℂ) (hν : ν.PosSemidef)
    (htν : ν.trace = 1) (m : ℕ) (hn : Fintype.card X = m + 2) (p : X → ℝ)
    (hp : p ∈ Set.range (simplexCoordinates X)) (ρ : X → Matrix B B ℂ)
    (hρ : ∀ x, (ρ x).PosSemidef ∧ (ρ x).trace = 1) :
    let A := signalBlocks p ρ
    let q := conditionalQ (fun x ↦ A x ⊗ₖ ν)
    ∃ hq : q ∈ calibratedCurveRange ν m, calibratedPhiInverse ν hν htν m q hq ≤
      1 - guessingProbability A := by
  obtain ⟨hA, ht⟩ := blocks_density p hp ρ hρ
  have he := optimal_error_range m hn p hp ρ hρ
  obtain ⟨h0, hu⟩ := calibrated_optimal_bound ν hν htν m hn _ hA ht
  have hq := And.intro h0 (hu.trans ((calibratedPhi_bijOn ν hν htν m).mapsTo he).2)
  exact ⟨hq, (calibratedPhiInverse_le_iff ν hν htν m hq he).2 hu⟩

end Papers.arxiv_2611_30220.Ancilla
