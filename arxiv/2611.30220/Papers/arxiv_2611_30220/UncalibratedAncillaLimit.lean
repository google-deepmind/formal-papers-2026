/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.RobustInverse

/-! The ordinary inverse after adjoining a maximally mixed ancilla, Section 6.3. -/

public section
noncomputable section
open Filter Set Matrix
open scoped Topology Kronecker MatrixOrder ComplexOrder
namespace Papers.arxiv_2611_30220.AncillaExamples
open Measurement ClassicalCurve AncillaLimit ConditionalContinuity CompactStability

/-- On the closed range of the ordinary curve, inputs tending to zero have inverse
values tending to zero. The inputs can equal zero at any index. -/
theorem ordinary_inverse_tendsto_zero (m : ℕ) (q : ℕ → ℝ) (hq : ∀ k, q k ∈ curveRange m)
    (h : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun k ↦ phiInverse m (q k) (hq k)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact .of_forall fun k ↦ ha.trans_le (phiInverse_mem m _ (hq k)).1
  · intro b hb
    by_cases hout : uniformError m < b
    · exact .of_forall fun k ↦ (phiInverse_mem m _ (hq k)).2.trans_lt hout
    have hmem : b ∈ Icc 0 (uniformError m) := ⟨hb.le, le_of_not_gt hout⟩
    have hz : (0 : ℝ) ∈ Icc 0 (uniformError m) := ⟨le_rfl, (uniformError_mem m).1⟩
    have hpos := phi_strictMono m hz hmem hb
    rw [phi_zero] at hpos
    filter_upwards [h (Iio_mem_nhds hpos)] with k hk
    have hlt := phiInverse_strictMono m (hq k) (phi_maps_to_curveRange m hmem) hk
    rwa [phiInverse_phi] at hlt

variable {X D : Type*} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]

/-- The extended conditional subentropy and the ordinary inverse lower bound both tend
to zero when the dimension of a maximally mixed independent ancilla tends to infinity. -/
theorem uncalibrated_ancilla_inverse_tendsto (m : ℕ) (hn : Fintype.card X = m + 2)
    (E : Ensemble X D) :
    let q := extendedQ (blocks E)
    Tendsto q atTop (𝓝 0) ∧ ∃ h : ∀ k, q k ∈ curveRange m,
      Tendsto (fun k ↦ phiInverse m (q k) (h k)) atTop (𝓝 0) := by
  intro q
  obtain ⟨_, _, hscaled, _⟩ :=
    uniform_ancilla_corollary m hn _ E.1.property _ (fun i ↦ (E.2 i).property)
  have hsmall : Tendsto (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h := hscaled.mul hsmall
  rw [mul_zero] at h
  have hq : Tendsto q atTop (𝓝 0) := h.congr fun k ↦ by
    change ((k + 1 : ℕ) : ℝ) * q k * (1 / ((k + 1 : ℕ) : ℝ)) = q k
    field_simp
  have hr (k : ℕ) : q k ∈ curveRange m := by
    let ν := uniformMatrix (Fin (k + 1))
    let S := fun i ↦ (E.2 i).1 ⊗ₖ ν
    have hS (i) : (S i).PosSemidef ∧ (S i).trace = 1 :=
      ⟨(E.2 i).property.1.kronecker (uniformMatrix_density _).1, by
        simp only [S, ν, Matrix.trace_kronecker, (E.2 i).property.2, (uniformMatrix_density _).2,
          one_mul]⟩
    have hb := optimal_discrimination_bound m hn _ E.1.property S hS
    have he := optimal_error_range m hn _ E.1.property S hS
    have heq : q k = conditionalQ (signalBlocks E.1 S) := by
      change conditionalQ (fun i ↦ ((E.1.val i • (E.2 i).1) ⊗ₖ ν)) =
        conditionalQ (fun i ↦ E.1.val i • ((E.2 i).1 ⊗ₖ ν))
      simp only [Matrix.smul_kronecker]
    rw [heq]
    exact ⟨hb.1, hb.2.1.trans (phi_maps_to_curveRange m he).2⟩
  exact ⟨hq, hr, ordinary_inverse_tendsto_zero m q hr hq⟩

end Papers.arxiv_2611_30220.AncillaExamples
