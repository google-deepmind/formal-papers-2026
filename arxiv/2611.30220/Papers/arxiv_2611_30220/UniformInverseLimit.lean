/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.UniformAncillaCurveLimit
public import Papers.arxiv_2611_30220.CalibratedInverse
public import Papers.arxiv_2611_30220.QuadraticDiscrimination

/-! Convergence of the calibrated inverse on the closed quadratic range in Corollary 26. -/
public section
noncomputable section
open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2611_30220.AncillaLimit
open Ancilla ClassicalCurve ConditionalContinuity Quadratic

/-- The radius of the calibrated inverse equals the uniform error. -/
theorem radius_eq (m : ℕ) : radius m = uniformError m := by
  unfold radius uniformError
  push_cast
  field_simp
  ring

/-- At every admissible error u, scaled arguments tending to g(u) have inverse values
tending to u. Interval bounds supply the outer side of the bracket at the endpoints. -/
theorem uniform_inverse_at_curve_tendsto (m : ℕ) (q : ℕ → ℝ)
    (hq : ∀ k, q k ∈ calibratedCurveRange (uniformMatrix (Fin (k + 1))) m)
    {u : ℝ} (hu : u ∈ Icc 0 (uniformError m))
    (hlim : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * q k) atTop (𝓝 (curve m u))) :
    Tendsto (fun k ↦ calibratedPhiInverse (uniformMatrix (Fin (k +
      1))) (uniformMatrix_density _).1 (uniformMatrix_density _).2 m (q k) (hq k))
      atTop (𝓝 u) := by
  let ν := fun k : ℕ ↦ uniformMatrix (Fin (k + 1))
  let x := fun k ↦ calibratedPhiInverse (ν k)
    (uniformMatrix_density _).1 (uniformMatrix_density _).2 m (q k) (hq k)
  have hx (k) := calibratedPhiInverse_spec (ν k)
    (uniformMatrix_density _).1 (uniformMatrix_density _).2 m (q k) (hq k)
  have mono : StrictMonoOn (curve m) (Icc 0 (uniformError m)) := by
    simpa only [radius_eq] using Quadratic.curve_strict m
  change Tendsto x atTop (𝓝 u)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases hneg : a < 0
    · exact .of_forall fun k ↦ hneg.trans_le (hx k).1.1
    have hmem : a ∈ Icc 0 (uniformError m) := ⟨le_of_not_gt hneg, ha.le.trans hu.2⟩
    have hlt := (uniform_ancilla_curve_tendsto m hmem).eventually_lt hlim (mono hmem hu ha)
    filter_upwards [hlt] with k hk
    have hc : calibratedPhi (ν k) m a < q k := (mul_lt_mul_iff_right₀ (by positivity :
      0 < ((k + 1 : ℕ) : ℝ))).mp hk
    rw [← (hx k).2] at hc
    exact ((calibratedPhi_strictMono (ν k)
      (uniformMatrix_density _).1 (uniformMatrix_density _).2 m).lt_iff_lt hmem (hx k).1).mp hc
  · intro b hb
    by_cases hout : uniformError m < b
    · exact .of_forall fun k ↦ (hx k).1.2.trans_lt hout
    have hmem : b ∈ Icc 0 (uniformError m) := ⟨hu.1.trans hb.le, le_of_not_gt hout⟩
    have hlt := hlim.eventually_lt (uniform_ancilla_curve_tendsto m hmem) (mono hu hmem hb)
    filter_upwards [hlt] with k hk
    have hc : q k < calibratedPhi (ν k) m b := (mul_lt_mul_iff_right₀ (by positivity :
      0 < ((k + 1 : ℕ) : ℝ))).mp hk
    rw [← (hx k).2] at hc
    exact ((calibratedPhi_strictMono (ν k)
      (uniformMatrix_density _).1 (uniformMatrix_density _).2 m).lt_iff_lt (hx k).1 hmem).mp hc

/-- The two endpoint limits hold for arbitrary sequences of admissible arguments,
including sequences whose terms are all strictly inside the respective curve ranges. -/
theorem uniform_inverse_endpoint_limits (m : ℕ) (q : ℕ → ℝ)
    (hq : ∀ k, q k ∈ calibratedCurveRange (uniformMatrix (Fin (k + 1))) m) :
    let z := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * q k
    let x := fun k ↦ calibratedPhiInverse (uniformMatrix (Fin (k +
      1))) (uniformMatrix_density _).1 (uniformMatrix_density _).2 m (q k) (hq k)
    (Tendsto z atTop (𝓝 0) → Tendsto x atTop (𝓝 0)) ∧
    (Tendsto z atTop (𝓝 (radius m / 2)) → Tendsto x atTop (𝓝 (uniformError m))) := by
  have hr := Quadratic.radius_pos m
  have hu : 0 ≤ uniformError m := (radius_eq m) ▸ hr.le
  have he : curve m (uniformError m) = radius m / 2 := by
    rw [← radius_eq, curve]
    field_simp [hr.ne']
    ring
  constructor
  · intro h
    apply uniform_inverse_at_curve_tendsto m q hq
      (show (0 : ℝ) ∈ Icc 0 (uniformError m) from ⟨le_rfl, hu⟩)
    simpa only [curve, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero] using h
  · intro h
    apply uniform_inverse_at_curve_tendsto m q hq
      (show uniformError m ∈ Icc 0 (uniformError m) from ⟨hu, le_rfl⟩)
    rwa [he]

end Papers.arxiv_2611_30220.AncillaLimit
