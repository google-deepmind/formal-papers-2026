/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.RobustInverse
import Papers.arxiv_2611_30220.UniformInverseLimit

/-! Stability of calibrated inversion as the ancillary dimension increases. -/
public section
noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace Papers.arxiv_2611_30220.Robust
open Matrix Measurement Pinching Ancilla AncillaLimit ClassicalCurve CompactStability
open MixedQubit ConditionalContinuity Quadratic
open scoped MatrixOrder ComplexOrder

variable {X D : Type*} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]

private theorem scaled_clipped_tendsto (K C q η δ : ℕ → ℝ) {c : ℝ}
    (hK : ∀ k, 0 < K k) (hb : ∀ k, C k - 2 * (η k + δ k / K k) ≤ q k ∧ q k ≤ C k)
    (hC : Tendsto (fun k ↦ K k * C k) atTop (𝓝 c))
    (hη : Tendsto (fun k ↦ K k * η k) atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k ↦ K k * q k) atTop (𝓝 c) := by
  have herror : Tendsto (fun k ↦ 2 * (K k * η k + δ k)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (tendsto_const_nhds (x := (2:ℝ))).mul (hη.add hδ)
  have hlow : Tendsto (fun k ↦ K k * C k - 2 * (K k * η k + δ k)) atTop (𝓝 c) := by
    simpa only [sub_zero] using hC.sub herror
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hC
  · intro k
    have h := mul_le_mul_of_nonneg_left (hb k).1 (hK k).le
    have heq : K k * (C k - 2 * (η k + δ k / K k)) =
        K k * C k - 2 * (K k * η k + δ k) := by field_simp [(hK k).ne']
    rwa [heq] at h
  · intro k
    exact mul_le_mul_of_nonneg_left (hb k).2 (hK k).le

/-- When the dimension-scaled evaluation tolerance and the trace-distance tolerance
tend to zero, the robust calibrated inverse converges to the quadratic inverse. -/
theorem calibrated_certificate_tendsto (m : ℕ) (hn : Fintype.card X = m + 2)
    (E : Ensemble X D) (F : ℕ → Ensemble X D) (v η δ : ℕ → ℝ)
    (hv : ∀ k, |v k - extendedQ (blocks (F k)) k| ≤ η k)
    (hd : ∀ k, traceDistance (jointState (blocks E)) (jointState (blocks (F k))) ≤ δ k)
    (hη : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * η k) atTop (𝓝 0))
    (hδ : Tendsto δ atTop (𝓝 0)) :
    let q := fun k : ℕ ↦ max 0 (v k - η k - δ k / ((k + 1 : ℕ) : ℝ))
    ∃ h : ∀ k, q k ∈ calibratedCurveRange (uniformMatrix (Fin (k + 1))) m,
      Tendsto (fun k ↦ calibratedPhiInverse _ (uniformMatrix_density _).1
        (uniformMatrix_density _).2 m (q k) (h k)) atTop (𝓝 (inverse m (statistic (blocks E))))
          := by
  intro q
  let K := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)
  let C := extendedQ (blocks E)
  have hK (k) : 0 < K k := by dsimp [K]; positivity
  have hr (k) := uniform_range m hn _ E.1.property _ (fun i ↦ (E.2 i).property) k
  have hb (k) : C k - 2 * (η k + δ k / K k) ≤ q k ∧ q k ≤ C k :=
    clipped_bracket (hr k).1 (hv k) (calibrated_state_error k E (F k) (hd k))
  have hm (k) : q k ∈ calibratedCurveRange (uniformMatrix (Fin (k + 1))) m :=
    ⟨le_max_left _ _, (hb k).2.trans (hr k).2⟩
  refine ⟨hm, ?_⟩
  obtain ⟨ha, ht⟩ := blocks_density _ E.1.property _ (fun i ↦ (E.2 i).property)
  have hrt : ∑ i, ((blocks E) i).trace.re = 1 := by
    simpa only [blocks, Matrix.trace_sum, Complex.re_sum,
      Complex.one_re] using congrArg Complex.re ht
  have hc := optimal_error_bound m hn (blocks E) ha hrt
  obtain ⟨hu, he⟩ := inverse_spec m _ ⟨hc.1, hc.2.1.trans (curve_le_max m _)⟩
  rw [radius_eq] at hu
  apply uniform_inverse_at_curve_tendsto m q hm hu
  rw [he]
  obtain ⟨_, _, hscaled, _⟩ :=
    uniform_ancilla_corollary m hn _ E.1.property _ (fun i ↦ (E.2 i).property)
  exact scaled_clipped_tendsto K C q η δ hK hb hscaled hη hδ

end Papers.arxiv_2611_30220.Robust
