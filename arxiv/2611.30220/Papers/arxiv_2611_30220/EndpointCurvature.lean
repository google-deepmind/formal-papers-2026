/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.EndpointCurvatureIntegral
public import Papers.arxiv_2611_30220.CalibratedInverse
public import Papers.arxiv_2611_30220.ErrorCurveInverse

/-! The quadratic loss from the uniform-error endpoint in Appendix F.1. -/
public section
noncomputable section
open Set Filter Asymptotics
open scoped BigOperators Topology
namespace Papers.arxiv_2611_30220.EndpointCurvature
open Papers.arxiv_2611_30220.ClassicalCurve
open Ancilla ConditionalContinuity
open Representations

private def direction (m : ℕ) : Option (Fin (m+1)) → ℝ
  | none => 1
  | some _ => -(1/(m+1 : ℝ))

private theorem direction_sum (m : ℕ) : ∑ i, direction m i = 0 := by
  simp only [direction, one_div, Fintype.sum_option, Finset.sum_neg_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  norm_num

private theorem direction_energy (m : ℕ) : ∑ i, (direction m i)^2 = (m+2 : ℝ)/(m+1 : ℝ) := by
  simp only [direction, one_div, Fintype.sum_option, one_pow, even_two, Even.neg_pow, inv_pow,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  field_simp
  ring

private theorem extremal_tangent (m : ℕ) (h : ℝ) (i : Option (Fin (m + 1))) :
    extremalVector m (uniformError m-h) i = 1/(m+2 : ℝ)+h*direction m i := by
  cases i <;> simp only [extremalVector, uniformError, Nat.cast_add, Nat.cast_ofNat, one_div,
    direction, mul_one, Nat.cast_one, mul_neg] <;> field_simp <;> ring

private theorem extremal_center (m : ℕ) (i : Option (Fin (m + 1))) :
    extremalVector m (uniformError m) i = 1/(m+2 : ℝ) := by
  simpa using extremal_tangent m 0 i

/-- For n=m+2 labels the ordinary endpoint coefficient is n²/(2(n²−1)). -/
theorem phi_endpoint_expansion (m : ℕ) :
    (fun h : ℝ ↦ phi m (uniformError m)-phi m (uniformError m-h)-
      ((m+2 : ℝ)^2/(2*((m+2 : ℝ)^2-1)))*h^2) =O[𝓝 0] (fun h ↦ h^3) := by
  have hnorm : ∑ _ : Option (Fin (m+1)), (1/(m+2 : ℝ)) = 1 := by
    simp only [one_div, Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; field_simp; ring
  have hh := uniform_tangent_expansion (direction m) (direction_sum m) _ (by positivity) hnorm
  rw [direction_energy] at hh
  have hc : (m+2 : ℝ)/(m+1 : ℝ)/2 /
      (1/(m+2 : ℝ)*(Fintype.card (Option (Fin (m + 1)))+1 : ℕ)) =
      (m+2 : ℝ)^2/(2*((m+2 : ℝ)^2-1)) := by
    simp only [one_div, Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    field_simp [show (m+2 : ℝ)^2-1 ≠ 0 by nlinarith [Nat.cast_nonneg (α:=ℝ) m]]
    ring
  rw [hc] at hh
  simpa only [phi,show extremalVector m (uniformError m) = _ from funext (extremal_center m),
    show ∀ h, extremalVector m (uniformError m-h) =
      _ from fun h ↦ funext (extremal_tangent m h)] using hh

/-- For n=m+2 labels and a uniform ancilla of size k the endpoint coefficient
is n²/(2(n−1)(nk+1)). The expansion includes k=1. -/
theorem uniform_calibratedPhi_endpoint_expansion (C : Type*) [Fintype C] [DecidableEq C]
    [Nonempty C] (m : ℕ) :
    (fun h : ℝ ↦ calibratedPhi (uniformMatrix C) m (uniformError m)-
        calibratedPhi (uniformMatrix C) m (uniformError m-h)-
      ((m+2 : ℝ)^2 / (2*(m+1 : ℝ)*((m+2 : ℝ)*(Fintype.card C : ℝ)+1)))*h^2)
      =O[𝓝 0] (fun h ↦ h^3) := by
  let k : ℝ := Fintype.card C
  have hk : 0 < k := Nat.cast_pos.mpr Fintype.card_pos
  let D := C × Option (Fin (m+1))
  let c := 1/(m+2 : ℝ)*(1/k)
  let v := fun z : D ↦ direction m z.2*(1/k)
  have hd : (Fintype.card D : ℝ) = k*(m+2 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, mul_eq_mul_left_iff, Nat.cast_eq_zero, Fintype.card_ne_zero,
      or_false, D, k]; ring
  have hv : ∑ z, v z = 0 := by
    dsimp only [D,v]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_mul,direction_sum,zero_mul,Finset.sum_const_zero]
  have hsq : ∑ z, (v z)^2 = (m+2 : ℝ)/(m+1 : ℝ)/k := by
    dsimp only [D,v]
    rw [Fintype.sum_prod_type]
    simp only [mul_pow,← Finset.sum_mul,direction_energy,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
    change k * _ * _ = _
    field_simp
  have hnorm : ∑ _ : D, c = 1 := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hd,c]
    field_simp
  have hh := uniform_tangent_expansion v hv c (by dsimp [c]; positivity) hnorm
  rw [hsq] at hh
  have hc : (m+2 : ℝ)/(m+1 : ℝ)/k/2/(c*(Fintype.card D+1 : ℕ)) =
      (m+2 : ℝ)^2 / (2*(m+1 : ℝ)*((m+2 : ℝ)*(Fintype.card C : ℝ)+1)) := by
    push_cast
    rw [hd]
    change _ = (m+2 : ℝ)^2/(2*(m+1 : ℝ)*((m+2 : ℝ)*k+1))
    dsimp [c]
    rw [mul_comm k (m+2 : ℝ)]
    field_simp
  rw [hc] at hh
  have hcenter : (fun z : D ↦ extremalVector m (uniformError m) z.2*(1/k)) = fun _ ↦ c :=
    funext fun z ↦ by rw [extremal_center]
  have ht (h : ℝ) : (fun z : D ↦ extremalVector m (uniformError m-h) z.2*(1/k)) =
      fun z ↦ c+h*v z := funext fun z ↦ by rw [extremal_tangent]; dsimp [c,v]; ring
  simp only [calibratedPhi,maximallyMixed_calibratedSubentropy_eq_classical,
    sub_sub_sub_cancel_right]
  convert hh using 1
  funext h
  rw [← hcenter,← ht h]

end Papers.arxiv_2611_30220.EndpointCurvature
