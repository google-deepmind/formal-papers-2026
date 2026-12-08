/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.RobustContinuity
public import Papers.arxiv_2611_30220.UniformAncillaCorollary
public import Papers.arxiv_2611_30220.SharpGuessingBound
import all Papers.arxiv_2611_30220.SharpGuessingBound

/-! Certificates for noisy evaluations of ordinary and ancilla-calibrated subentropy. -/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Robust

open Matrix Set Measurement ClassicalCurve CompactStability MixedQubit
open Ancilla AncillaLimit ConditionalContinuity
open scoped BigOperators MatrixOrder ComplexOrder Kronecker

variable {X D : Type*} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]

/-- The clipped argument lies below the true value, within twice the combined error. -/
theorem clipped_bracket {q s v η r : ℝ} (hq : 0 ≤ q) (hev : |v - s| ≤ η) (hst : |s - q| ≤ r) :
    q - 2 * (η + r) ≤ max 0 (v - η - r) ∧ max 0 (v - η - r) ≤ q := by
  rw [abs_le] at hev hst
  exact ⟨le_trans (by linarith [hev.1,hst.1]) (le_max_right _ _),
    max_le hq (by linarith [hev.2,hst.2])⟩

/-- Clipping a certified lower estimate and inverting gives a lower bound on the true error. -/
theorem ordinary_certificate (m : ℕ) (hn : Fintype.card X = m + 2) (E F : Ensemble X D)
    {v η R : ℝ} (hv : |v - conditionalQ (blocks F)| ≤ η)
    (hR : |conditionalQ (blocks F) - conditionalQ (blocks E)| ≤ R) :
    ∃ h : max 0 (v - η - R) ∈ curveRange m, phiInverse m (max 0 (v - η - R)) h ≤ error E := by
  have he := optimal_error_range m hn _ E.1.property _ (fun x ↦ (E.2 x).property)
  have h := optimal_discrimination_bound m hn _ E.1.property _ (fun x ↦ (E.2 x).property)
  have hl := (clipped_bracket h.1 hv hR).2.trans h.2.1
  have hr : max 0 (v - η - R) ∈ curveRange m :=
    ⟨le_max_left _ _, hl.trans (phi_maps_to_curveRange m he).2⟩
  exact ⟨hr, inverse_le_error m hr he hl⟩

/-- Certificate using the full three-term uncertainty radius in Section 6.4. -/
theorem ordinary_certificate_of_trace_distance (m : ℕ) (hn : Fintype.card X = m + 2)
    (E F : Ensemble X D) {v η δ : ℝ} (hv : |v - conditionalQ (blocks F)| ≤ η)
    (hd : traceDistance (jointState (blocks E)) (jointState (blocks F)) ≤ δ) :
    let R := min δ (min (dimensionModulus (Fintype.card X * Fintype.card D) δ +
      dimensionModulus (Fintype.card D) δ) (phi m (uniformError m)))
    ∃ h : max 0 (v - η - R) ∈ curveRange m, phiInverse m (max 0 (v - η - R)) h ≤ error E :=
  ordinary_certificate m hn E F hv (conditional_continuity m hn E F hd)

/-- Appending a uniform ancilla divides the state-error contribution by its dimension. -/
theorem calibrated_state_error (k : ℕ) (E F : Ensemble X D) {δ : ℝ}
    (hd : traceDistance (jointState (blocks E)) (jointState (blocks F)) ≤ δ) :
    |extendedQ (blocks F) k - extendedQ (blocks E) k| ≤ δ / (k + 1 : ℕ) := by
  obtain ⟨he, hte⟩ := blocks_density _ E.1.property _ (fun i ↦ (E.2 i).property)
  obtain ⟨hf, htf⟩ := blocks_density _ F.1.property _ (fun i ↦ (F.2 i).property)
  have hc := (cq_maximallyMixed_ancilla_continuity (Fin (k + 1)) (blocks E) (blocks F)
    he hf hte htf).2
  simp only [blockConditionalQ_eq, blockDiagonal_eq_reindex_joint, traceDistance_reindex,
    Fintype.card_fin] at hc
  exact hc.trans (div_le_div_of_nonneg_right hd (by positivity))

/-- Certified numerical inversion with both state error and evaluation error. -/
theorem calibrated_certificate (m : ℕ) (hn : Fintype.card X = m + 2) (k : ℕ) (E F : Ensemble X D)
    {v η δ : ℝ} (hv : |v - extendedQ (blocks F) k| ≤ η)
    (hd : traceDistance (jointState (blocks E)) (jointState (blocks F)) ≤ δ) :
    let q := max 0 (v - η - δ / (k + 1 : ℕ))
    let ν := uniformMatrix (Fin (k + 1))
    ∃ h : q ∈ calibratedCurveRange ν m, calibratedPhiInverse ν (uniformMatrix_density _).1
      (uniformMatrix_density _).2 m q h ≤ error E := by
  dsimp only
  have he := optimal_error_range m hn _ E.1.property _ (fun i ↦ (E.2 i).property)
  have hh := ((uniform_ancilla_corollary m hn _ E.1.property _ (fun i ↦ (E.2 i).property)).1 k)
  have hr := uniform_range m hn _ E.1.property _ (fun i ↦ (E.2 i).property) k
  have hq := (clipped_bracket hh.1 hv (calibrated_state_error k E F hd)).2
  let ν := uniformMatrix (Fin (k + 1))
  have hmem : max 0 (v - η - δ / (k + 1 : ℕ)) ∈ calibratedCurveRange ν m :=
    ⟨le_max_left _ _, hq.trans hr.2⟩
  exact ⟨hmem, (calibratedPhiInverse_le_iff _ (uniformMatrix_density _).1
    (uniformMatrix_density _).2 m hmem he).2 (hq.trans hh.2.1)⟩

end Papers.arxiv_2611_30220.Robust
