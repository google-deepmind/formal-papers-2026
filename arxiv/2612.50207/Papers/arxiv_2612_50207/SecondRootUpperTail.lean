/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SchurAboveFullRoot
public import Papers.arxiv_2612_50207.PositiveExteriorRootBound
import Mathlib.Tactic

/-! # Upper tail of the second full ridge root at fixed penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory Set
open scoped Topology

variable {p q : ℕ → ℕ} {Ω κ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (κ n)]
local notation "J" n => Fin (p n) ⊕ Fin (q n)

/-- At any fixed level strictly above the noise edge, the chance that the second
full root reaches that level tends to zero. The exterior Schur limits suffice,
including when the signal is exactly at the detection threshold. -/
theorem secondRoot_upper_tail_of_exterior_schur
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : ∀ n, Ω n → Matrix (Fin n) (J n) ℝ}
    {U : ∀ n, Matrix (J n) (J n) ℝ} {order : ∀ n, Fin 2 ⊕ κ n ≃ J n}
    {g k x y ρ : ℝ} (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hext : ∀ t > (candidateEdgeValues g k (x,y)).1,
      HasExteriorSchurLimit P Z U order x y t (outlierSignalSchur g k x y ρ t))
    (hU : ∀ n, IsUnit (U n)) (dim : ∀ n, 2 ≤ Fintype.card (J n))
    {t : ℝ} (ht : (candidateEdgeValues g k (x,y)).1 < t) :
    Tendsto (fun n ↦ P n {ω | t ≤ selectedRidgeRoot x y ((1 : Fin 2).castLE (dim n))
      (empiricalGram (Z n ω))}) atTop (𝓝 0) := by
  by_cases hsub : ρ^2 ≤ scalarCriticalSquaredCorrelation g k x y (stationaryPoint g k (x,y))
  · have upper := (hext t ht).upper_tail_of_posDef
        (exteriorSchur_posDef_of_le_critical hg hk hx hy hsub ht) hU hx hy
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper (fun _ ↦ zero_le)
    exact fun n ↦ measure_mono fun _ h ↦ ⟨(1 : Fin 2).castLE (dim n), h⟩
  · obtain ⟨hw,hr⟩ := performanceCoordinate_outlier_spec (z := (x,y)) hg hk hx hy (lt_of_not_ge hsub)
    obtain ⟨hes,hneg,_⟩ := outlier_schur_signs hg hk hx hy hw hr
    -- Test strictly between the edge and both the given level and the outlier.
    obtain ⟨a,hea,ha⟩ := exists_between (lt_min hes ht)
    obtain ⟨has,hat⟩ := lt_min_iff.mp ha
    have hcount := ((hext a hea).root_count (hneg a hea has) hU hx hy dim).2
    have hbad := (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) _)).mp hcount
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad (fun _ ↦ zero_le)
    exact fun _ ↦ measure_mono fun _ h ↦ Or.inr (hat.le.trans h)

end Papers.arxiv_2612_50207.SphericalDesign
