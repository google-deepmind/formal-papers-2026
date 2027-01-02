/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OraclePenaltyTransfer
import Mathlib.Tactic

/-! # Exterior trace limits along convergent penalty sequences -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Filter MeasureTheory Set
open scoped Topology MatrixOrder Matrix.Norms.L2Operator

/-- An exterior margin and four limiting effective traces at a positive penalty pair
persist along any deterministic sequence converging to that pair. -/
theorem PairedBulkRestoration.exterior_effective_moving {p q : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {T : Bool → ∀ n, Ω n → Matrix (Fin n) (Fin (p n+1) ⊕ Fin (q n+1)) ℝ}
    {ρ g k x y : ℝ} (B : PairedBulkRestoration P T ρ)
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n:ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n:ℝ)/n) atTop (𝓝 k)) (c : Bool)
    {t η : ℝ} (ht : 0 < t) (hη : 0 < η) (xn yn : ℕ → ℝ)
    (hxn : Tendsto xn atTop (𝓝 x)) (hyn : Tendsto yn atTop (𝓝 y))
    {F : Matrix (Fin 2) (Fin 2) ℝ}
    (hgap : Tendsto (fun n ↦ P n {ω | ¬ BulkExterior n x y t η (B.noise c n ω)}) atTop (𝓝 0))
    (heff : ∀ i j, TendsToZeroInProbability P (fun n ω ↦
      (effectiveBlock n x y t i j (B.noise c n ω)).trace/n - F i j)) :
    ∃ ζ > 0, Tendsto (fun n ↦ P n {ω | ¬ BulkExterior n (xn n) (yn n) t ζ (B.noise c n ω)})
      atTop (𝓝 0) ∧ ∀ i j, TendsToZeroInProbability P (fun n ω ↦
        (effectiveBlock n (xn n) (yn n) t i j (B.noise c n ω)).trace/n - F i j) := by
  refine ⟨min (η/2) (t/2), lt_min (half_pos hη) (half_pos ht), ?_, ?_⟩
  · have hδ := (penalty_displacement_tendsto t hxn hyn).eventually_lt_const
      (half_pos (mul_pos (lt_min hx hy) (half_pos hη)))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgap
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hδ,hxn.eventually_const_lt hx,hyn.eventually_const_lt hy] with n hn hx' hy'
    exact measure_mono fun ω hbad hw ↦
      hbad (bulk_oracle_penalty_exterior n (B.noise c n ω) hx hy hx' hy' ht hη hw hn.le)
  · let b := (min x y * η)/2
    have hb : 0 < b := half_pos (mul_pos (lt_min hx hy) hη)
    let d n := t * max |xn n-x| |yn n-y|
    let v n := (1/b)^2 * d n
    have hd : Tendsto d atTop (𝓝 0) := penalty_displacement_tendsto t hxn hyn
    have hv : Tendsto v atTop (𝓝 0) := by simpa only [mul_zero] using hd.const_mul ((1/b)^2)
    obtain ⟨D,_,hD⟩ := B.endpoint_design_bound hg hk hp hq c
    let E n := {ω | BulkExterior n x y t η (B.noise c n ω)}
    let G n := E n ∩ {ω | (Real.sqrt n)⁻¹ * ‖B.noise c n ω‖ ≤ D}
    have hG : Tendsto (fun n ↦ P n (G n)ᶜ) atTop (𝓝 0) := by
      have H := hgap.add hD
      rw [zero_add] at H
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ ↦ zero_le)
      intro n
      change P n (G n)ᶜ ≤ _
      rw [show (G n)ᶜ = (E n)ᶜ ∪ {ω | (Real.sqrt n)⁻¹ * ‖B.noise c n ω‖ ≤ D}ᶜ from compl_inter _ _]
      exact measure_union_le _ _
    intro i j
    have herr : Tendsto (fun n ↦ ((|t|+1)^2*D^2)*v n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hv.const_mul ((|t|+1)^2*D^2)
    apply probability_transfer hG herr _ (heff i j)
    filter_upwards [hd.eventually_lt_const hb] with n hn
    intro ω hω
    have hrows : bulkRowCount c n ≤ n := by cases c <;> simp [bulkRowCount]
    have hR := (bulk_oracle_penalty_resolvent n (B.noise c n ω) hx hy ht.le hη hω.1 hn.le).2
    exact abs_transfer _ _ (F i j) _ (effectiveBlock_penalty_trace_le n (B.noise c n ω)
      hrows hω.2 hR i j)

end Papers.arxiv_2612_50207.SphericalDesign
