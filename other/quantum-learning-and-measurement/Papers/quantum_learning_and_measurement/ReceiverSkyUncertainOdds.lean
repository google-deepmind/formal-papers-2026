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

public import Papers.quantum_learning_and_measurement.ReceiverSkyRadial

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The exact loss of binary discrimination under two independent sky uncertainties
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver
open Family

/-- `guaranteed` is given by `(1+Real.sin (response * max 0 (‖B-A‖-(r+s))))/2`. -/
def guaranteed (A B : ℂ) (r s : ℝ) :=
  (1+Real.sin (response * max 0 (‖B-A‖-(r+s))))/2

theorem uncertain_value (A B : ℂ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Family.value (gaps (uncertainSky A r) (uncertainSky B s)) ⊥ = guaranteed A B r s := by
  rw [Family.value,disk_gap A B hr hs,static_least _ (add_nonneg hr hs)]
  rfl

theorem uncertain_odds (A B : ℂ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : response * (‖B - A‖ + (r + s)) ≤ π / 2) (p : ℝ) :
    ((∃ R, familyGuarantee (uncertainSky A r) (uncertainSky B s) ⊥ R p) ↔
      p ≤ guaranteed A B r s) ∧
    ((∃ (u : Times → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
        familyGuarantee (uncertainSky A r) (uncertainSky B s) ⊥ (tideReading hu M) p) ↔
      p ≤ guaranteed A B r s) := by
  have hc := gaps_convex (disk_convex A r) (disk_convex B s)
  have he : Family.Small (gaps (uncertainSky A r) (uncertainSky B s)) ⊥ := by
    rw [disk_gap A B hr hs]
    exact static_envelope _ _ h
  rw [← uncertain_value A B hr hs]
  exact family_equality (sky_nonempty A hr) (sky_nonempty B hs) hc he p

theorem indistinct_skies (A B : ℂ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (∃ x, x ∈ uncertainSky A r ∧ x ∈ uncertainSky B s) ↔ ‖B-A‖ ≤ r+s := by
  constructor
  · rintro ⟨x,hx,hy⟩
    have hz : 0 ∈ gaps (uncertainSky A r) (uncertainSky B s) :=
      ⟨x,hx,x,hy,sub_self _⟩
    rw [disk_gap A B hr hs] at hz
    obtain ⟨u,hu,he⟩ := hz
    have h0 : u = 0 := by
      have h₁ := sky_intensity u
      rw [he,norm_zero] at h₁
      exact norm_eq_zero.mp ((mul_eq_zero.mp h₁.symm).resolve_left response_positive.ne')
    simpa only [Metric.mem_closedBall,h0,dist_zero_left] using hu
  · intro h
    have hz : 0 ∈ gaps (uncertainSky A r) (uncertainSky B s) := by
      rw [disk_gap A B hr hs]
      exact ⟨0,by simpa only [Metric.mem_closedBall,dist_zero_left] using h,map_zero _⟩
    obtain ⟨a,ha,b,hb,hab⟩ := hz
    exact ⟨a,ha,(sub_eq_zero.mp hab) ▸ hb⟩

/-- The exact coincidence obstruction has no small-angle hypothesis. -/
theorem confusion (A B : ℂ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : ‖B - A‖ ≤ r + s) (N : Submodule ℝ (Tape Times)) (R : Sensor (Tape Times) Bool)
    {p : ℝ} (hp : familyGuarantee (uncertainSky A r) (uncertainSky B s) N R p) :
    p ≤ 1/2 := by
  obtain ⟨x,h₁,h₂⟩ := (indistinct_skies A B hr hs).mpr h
  have hh := hp x h₁ x h₂ 0 N.zero_mem
  have hn := (R.normalized (x+0)).2
  rw [Fintype.sum_bool] at hn
  linarith only [hh,hn]

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
