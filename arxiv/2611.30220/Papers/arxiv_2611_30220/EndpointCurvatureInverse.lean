/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.EndpointCurvature
public import Papers.arxiv_2611_30220.EndpointCurvatureSensitivity

/-! The asymptotic constants for the two genuine inverse functions in Appendix F.1. -/
public section
noncomputable section
open Set Filter
open scoped Topology
namespace Papers.arxiv_2611_30220.EndpointCurvature
open Papers.arxiv_2611_30220.ClassicalCurve
open Measurement
open Ancilla ConditionalContinuity
open Representations

private theorem endpoint_pos (m : ℕ) : 0 < uniformError m := by
  have hn : (1 : ℝ) < (m+2 : ℕ) := by exact_mod_cast (by omega : 1 < m+2)
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr hn)

/-- The ordinary inverse, for any approach to the endpoint from below through its domain. -/
theorem phiInverse_endpoint_sensitivity {α : Type*} {l : Filter α} (m : ℕ) (q : α → ℝ)
    (hr : ∀ i, q i ∈ curveRange m) (hq : Tendsto q l (𝓝[<] (phi m (uniformError m)))) :
    Tendsto (fun i ↦ (uniformError m-phiInverse m (q i) (hr i))/
        Real.sqrt (phi m (uniformError m)-q i)) l
      (𝓝 (1/Real.sqrt ((m+2 : ℝ)^2 / (2*((m+2 : ℝ)^2-1))))) := by
  have hden : 0 < (m+2 : ℝ)^2-1 := by nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  exact inverse_endpoint_sensitivity (phi m) _ _ (endpoint_pos m) (by positivity) (phi_strictMono m)
    (phi_endpoint_expansion m) q _ (fun i ↦ phiInverse_mem m (q i) (hr i))
    (fun i ↦ phi_phiInverse m (q i) (hr i)) hq

/-- The inverse calibrated by any maximally mixed ancilla obeys the same square-root law
with its dimension-dependent coefficient. -/
theorem uniform_calibratedPhiInverse_endpoint_sensitivity {α : Type*} {l : Filter α}
    (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] (m : ℕ) (q : α → ℝ)
    (hr : ∀ i, q i ∈ calibratedCurveRange (uniformMatrix C) m)
    (hq : Tendsto q l (𝓝[<] (calibratedPhi (uniformMatrix C) m (uniformError m)))) :
    Tendsto (fun i ↦ (uniformError m - calibratedPhiInverse (uniformMatrix C)
      (uniformMatrix_density _).1 (uniformMatrix_density _).2 m (q i) (hr i)) /
      Real.sqrt (calibratedPhi (uniformMatrix C) m (uniformError m)-q i)) l
      (𝓝 (1/Real.sqrt ((m+2 : ℝ)^2 /
        (2*(m+1 : ℝ)*((m+2 : ℝ)*(Fintype.card C : ℝ)+1))))) := by
  exact inverse_endpoint_sensitivity (calibratedPhi (uniformMatrix C) m) _ _ (endpoint_pos m)
    (by positivity)
      (calibratedPhi_strictMono _ (uniformMatrix_density _).1 (uniformMatrix_density _).2 _)
        (uniform_calibratedPhi_endpoint_expansion C m)
    q _ (fun i ↦ (calibratedPhiInverse_spec _ (uniformMatrix_density _).1
      (uniformMatrix_density _).2 m (q i) (hr i)).1)
    (fun i ↦ (calibratedPhiInverse_spec _ (uniformMatrix_density _).1
      (uniformMatrix_density _).2 m (q i) (hr i)).2) hq

end Papers.arxiv_2611_30220.EndpointCurvature
