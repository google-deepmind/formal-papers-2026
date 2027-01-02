/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic

/-! # Densities of finite product measures

The induction for nonnegative integrals follows mathlib's proof of
`MeasureTheory.integral_fin_nat_prod_eq_prod` for scalar integrals. -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory Set
open scoped ENNReal

private theorem lintegral_fin_product {n : ℕ} {E : Fin n → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (f : (i : Fin n) → E i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ∫⁻ x : E 0 × ((i : Fin n) → E i.succ),
          f 0 x.1 * ∏ i : Fin n, f i.succ (x.2 i)
          ∂((μ 0).prod (Measure.pi fun i : Fin n ↦ μ i.succ)) := by
        rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
          (MeasurableEquiv.measurableEmbedding _)]
        apply lintegral_congr
        intro x
        rw [Fin.prod_univ_succ]
        rfl
      _ = (∫⁻ x, f 0 x ∂μ 0) * ∏ i : Fin n, ∫⁻ x, f i.succ x ∂μ i.succ := by
        have hm : Measurable (fun x : (i : Fin n) → E i.succ ↦ ∏ i, f i.succ (x i)) :=
          Finset.measurable_prod _ fun i _ ↦ (hf i.succ).comp (measurable_pi_apply i)
        rw [lintegral_prod_mul (μ := μ 0) (ν := Measure.pi (fun i : Fin n ↦ μ i.succ))
          (hf 0).aemeasurable hm.aemeasurable, ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)]
      _ = _ := (Fin.prod_univ_succ (fun i ↦ ∫⁻ x, f i x ∂μ i)).symm

private theorem lintegral_finite_product {ι : Type*} [Fintype ι] {E : ι → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : ι) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (f : (i : ι) → E i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂μ i := by
  let e := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft _ e).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  exact lintegral_fin_product _ fun i ↦ hf (e i)

/-- The density of a finite product is the product of its marginal densities. -/
theorem pi_withDensity_product {ι : Type*} [Fintype ι] {E : ι → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} (μ : (i : ι) → Measure (E i)) [∀ i, SigmaFinite (μ i)]
    (f : (i : ι) → E i → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i ↦ (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity (fun x ↦ ∏ i, f i (x i)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    lintegral_finite_product f hf]
  exact Finset.prod_congr rfl fun i _ ↦ (withDensity_apply _ (hs i)).symm

end Papers.arxiv_2612_50207
