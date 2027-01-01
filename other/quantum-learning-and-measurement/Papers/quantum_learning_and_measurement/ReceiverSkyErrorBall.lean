/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.ReceiverSkyS2Odds
public import Papers.quantum_learning_and_measurement.ReceiverDecisionFamilyMinimax

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Sharp loss for an unknown error in the integrated tidal signal
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The radius is a total weighted error in the waveform. The common
background is a separate linear space. -/
theorem disk_radius (e : E) (N : Submodule ℝ E) {r : ℝ} (h : 0 ≤ r) :
    Family.least (closedBall e r) N = max 0 (infDist e (N : Set E) - r) := by
  let := FiniteDimensional.proper ℝ E
  let d := infDist e (N : Set E)
  obtain ⟨z,hz,hd⟩ := N.isClosed_of_finiteDimensional.exists_infDist_eq_dist N.nonempty e
  apply le_antisymm
  · rcases le_or_gt d r with ha|ha
    · have hh : z ∈ closedBall e r := by rwa [mem_closedBall,dist_comm,← hd]
      apply le_trans (Family.lower N hh)
      rw [infDist_zero_of_mem hz]
      exact le_max_left _ _
    · have hp := h.trans_lt ha
      obtain ⟨y,h₁,h₂⟩ := exists_dist_eq e z
        (div_nonneg (sub_nonneg.mpr ha.le) hp.le) (div_nonneg h hp.le)
        (show (d-r)/d+r/d = 1 by field_simp; ring)
      have hy : y ∈ closedBall e r := by
        rw [mem_closedBall,dist_comm,h₁,← hd]
        exact le_of_eq (div_mul_cancel₀ r hp.ne')
      apply le_trans (Family.lower N hy)
      apply le_trans (infDist_le_dist_of_mem hz)
      rw [h₂,← hd]
      exact le_trans (div_mul_cancel₀ (d-r) hp.ne').le (le_max_right _ _)
  · apply Family.greatest (nonempty_closedBall.mpr h)
    intro a ha
    refine max_le infDist_nonneg ?_
    rw [mem_closedBall,dist_comm] at ha
    have hh := infDist_le_infDist_add_dist (s := (N : Set E)) (x:=e) (y:=a)
    linarith only [ha,hh]

variable {ι : Type} [Fintype ι]

/-- `resilient` is given by `∃ R, apparatus.{0} R ∧ ∀ f ∈ closedBall e r, ∀ x ∈ N, p ≤
averageSuccess R f x`. -/
def resilient (e : Tape ι) (N : Submodule ℝ (Tape ι)) (r p : ℝ) : Prop :=
  ∃ R, apparatus.{0} R ∧ ∀ f ∈ closedBall e r, ∀ x ∈ N, p ≤ averageSuccess R f x

theorem robust_odds (e : Tape ι) (N : Submodule ℝ (Tape ι)) {r : ℝ} (hr : 0 ≤ r)
    (hu : infDist e (N : Set _) + r ≤ π / 2) (p : ℝ) :
    resilient e N r p ↔ p ≤ (1+Real.sin (max 0 (infDist e (N : Set _) - r)))/2 := by
  have h : Family.Small (closedBall e r) N := by
    intro f hf
    exact infDist_le_infDist_add_dist.trans ((add_le_add le_rfl (mem_closedBall.mp hf)).trans hu)
  have hv := (Family.minimax (nonempty_closedBall.mpr hr) (convex_closedBall e r) h p).1
  rw [Family.value,disk_radius e N hr] at hv
  exact hv

theorem robust_test (e : Tape ι) (N : Submodule ℝ (Tape ι)) {r : ℝ} (hr : 0 ≤ r)
    (hu : infDist e (N : Set _) + r ≤ π / 2) :
    (∃ p, 1/2 < p ∧ resilient e N r p) ↔ r < infDist e (N : Set _) := by
  constructor
  · rintro ⟨p,hp,h⟩
    by_contra! hn
    rw [robust_odds e N hr hu,max_eq_left (sub_nonpos.mpr hn),Real.sin_zero,add_zero] at h
    exact hp.not_ge h
  · intro hl
    have hs := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hl)
      (by linarith only [hu,hr,Real.pi_pos])
    simp_rw [robust_odds e N hr hu,max_eq_right (sub_nonneg.mpr hl.le)]
    exact ⟨_,by linarith only [hs],le_rfl⟩

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
