/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.UniformErrorEndpoint

/-! Second-order expansion of the product of reciprocal factors in the determinant formula. -/
public section
noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace Papers.arxiv_2611_30220.EndpointCurvature

private theorem product_expansion {I : Type*} (s : Finset I) (v : I → ℝ) :
    ∃ R : ℝ → ℝ, Continuous R ∧ ∀ z : ℝ,
      (∏ i ∈ s, (1 + v i * z)) = 1 + (∑ i ∈ s, v i) * z +
        ((∑ i ∈ s, v i) ^ 2 - ∑ i ∈ s, v i ^ 2) / 2 * z ^ 2 + z ^ 3 * R z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0,continuous_const,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨R,hR,he⟩ := ih
    refine ⟨fun z ↦ (1+v i*z)*R z + v i*((∑ j ∈ s, v j)^2-∑ j ∈ s, v j^2)/2,by fun_prop,?_⟩
    intro z
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, he]
    ring

/-- For any tangent vector with coordinate sum zero the reciprocal product has quadratic
coefficient equal to half the sum of squared coordinates and a uniform cubic remainder. -/
theorem reciprocal_product_remainder {I : Type*} [Fintype I] (v : I → ℝ) (hv : ∑ i, v i = 0) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ z : ℝ, |z| < δ →
      |(∏ i, (1 + v i * z))⁻¹ - 1 - (∑ i, v i ^ 2) / 2 * z ^ 2| ≤ C*|z|^3 := by
  let a := (∑ i, v i^2)/2
  let P := fun z : ℝ ↦ ∏ i, (1+v i*z)
  have hP : Continuous P := by dsimp [P]; fun_prop
  have h0 : P 0 = 1 := by simp [P]
  obtain ⟨R,hR,he⟩ := product_expansion Finset.univ v
  have hp (z : ℝ) : P z = 1-a*z^2+z^3*R z := by
    dsimp only [P]
    rw [he, hv]; dsimp only [a]; ring
  let B := fun z : ℝ ↦ (-R z + a^2*z-a*z^2*R z)/P z
  have hB : ContinuousAt B 0 := by
    unfold B
    exact (by fun_prop : Continuous (fun z : ℝ ↦ -R z + a^2*z-a*z^2*R z)).continuousAt.div
      hP.continuousAt (by rw [h0]; norm_num)
  have hbound : ∀ᶠ z in 𝓝 (0:ℝ), |B z| < |B 0|+1 :=
    hB.abs.eventually_lt_const (by linarith)
  have hpos : ∀ᶠ z in 𝓝 (0:ℝ), 0 < P z :=
    hP.continuousAt.eventually_const_lt (by rw [h0]; norm_num)
  obtain ⟨δ,hd,hh⟩ := Metric.eventually_nhds_iff.mp (hbound.and hpos)
  refine ⟨|B 0|+1,δ,by positivity,hd,?_⟩
  intro z hz
  obtain ⟨hb,hn⟩ := hh (by simpa only [Real.dist_eq,sub_zero] using hz)
  have id : (P z)⁻¹ - 1 - a*z^2 = z^3 * B z := by
    dsimp only [B]
    apply (mul_left_inj' hn.ne').mp
    calc
      _ = 1 - (1+a*z^2)*P z := by field_simp; ring
      _ = z^3*(-R z+a^2*z-a*z^2*R z) := by rw [hp]; ring
      _ = _ := by field_simp
  change |(P z)⁻¹ - 1 - a*z^2| ≤ _
  rw [id, abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hb.le (pow_nonneg (abs_nonneg z) _)

end Papers.arxiv_2611_30220.EndpointCurvature
