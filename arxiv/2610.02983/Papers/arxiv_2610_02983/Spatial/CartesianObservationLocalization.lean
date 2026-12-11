module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Spatial.CartesianKuhnHatSupport
public import Papers.arxiv_2610_02983.Spatial.AllowedCartesianDiagonalTest
import Mathlib.Topology.MetricSpace.Thickening

/-! Actual Cartesian node restriction and reconstruction locality on the
inner observation region, with a mesh threshold from compact containment. -/
public noncomputable section

open MeasureTheory Set
open scoped BigOperators
namespace Papers.arxiv_2610_02983
variable {d : ℕ}
attribute [local instance] Classical.propDecidable

/-- The nodal cutoff that retains the values at Cartesian interior points lying in the
observation region. -/
@[expose]
def cartesianObservedState (o δ : Fin d → ℝ) (N : Fin d → ℕ)
    (ω : Set (SpatialCoordinates d)) :
    (CartesianInteriorIndex N → ℝ) →ₗ[ℝ] (CartesianInteriorIndex N → ℝ) :=
  cartesianNodalMultiplier o δ N (ω.indicator (fun _ => (1:ℝ)))

theorem cartesianObservedState_apply (o δ : Fin d → ℝ) (N : Fin d → ℕ)
    (ω : Set (SpatialCoordinates d)) (f : CartesianInteriorIndex N → ℝ)
    (a : CartesianInteriorIndex N) :
    cartesianObservedState o δ N ω f a=if cartesianInteriorPoint o δ N a ∈ ω then f a else 0 := by
  classical
  change ω.indicator (fun _ => (1:ℝ)) (cartesianInteriorPoint o δ N a)*f a=_
  by_cases ha : cartesianInteriorPoint o δ N a ∈ ω <;> simp [ha]

theorem cartesianKuhnHat_support_dist (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (h : ℝ) (hh : 0 < h) (hstep : ∀ j, δ j ≤ h)
    (a : CartesianInteriorIndex N) {x : SpatialCoordinates d}
    (hx : cartesianKuhnHat o δ hδ N (cartesianInteriorLatticeIndex N a) x ≠ 0) :
    dist (cartesianInteriorPoint o δ N a) x ≤ (d:ℝ)*h := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cartesianKuhnHat_support_subset o δ hδ N _ hx)
  by_cases hn : cartesianGridPoint o δ (cartesianInteriorLatticeIndex N a) ∈
      Set.range (cartesianFiniteSimplex o δ hδ N i).points
  · rw [ite_eq_left hn] at hi
    obtain ⟨k,hk⟩ := hn
    apply cartesianKuhnSimplex_dist_le o δ hδ _ i.2 h hh hstep _ hi
    change cartesianGridPoint o δ (cartesianInteriorLatticeIndex N a) ∈ _
    rw [← hk]
    exact subset_convexHull ℝ _ (Set.mem_range_self k)
  · simp only [ite_eq_right hn,mem_empty_iff_false] at hi

theorem cartesianKuhnReconstruction_observed_eq
    (ω₀ ω : Set (SpatialCoordinates d)) (hcompact : IsCompact (closure ω₀))
    (hω : IsOpen ω) (hinc : closure ω₀ ⊆ ω) :
    ∃ h₀ > (0:ℝ), ∀ (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j) (N : Fin d → ℕ)
      (h : ℝ), 0 < h → h ≤ h₀ → (∀ j, δ j ≤ h) →
    ∀ (f : CartesianInteriorIndex N → ℝ),
      EqOn (cartesianKuhnReconstruction o δ hδ N f)
        (cartesianKuhnReconstruction o δ hδ N (cartesianObservedState o δ N ω f)) ω₀ := by
  classical
  obtain ⟨r,hr,hbuffer⟩ := hcompact.exists_cthickening_subset_open hω hinc
  refine ⟨r/(d+1:ℝ),by positivity,?_⟩
  intro o δ hδ N h hh hsmall hstep f x hx
  unfold cartesianKuhnReconstruction
  apply Finset.sum_congr rfl
  intro a _
  rw [cartesianObservedState_apply]
  by_cases ha : cartesianInteriorPoint o δ N a ∈ ω
  · rw [ite_eq_left ha]
  · rw [ite_eq_right ha,zero_mul]
    have hz : cartesianKuhnHat o δ hδ N (cartesianInteriorLatticeIndex N a) x=0 := by
      by_contra hn
      apply ha
      apply hbuffer
      apply Metric.mem_cthickening_of_dist_le _ x r _ (subset_closure hx)
      have hd := cartesianKuhnHat_support_dist o δ hδ N h hh hstep a hn
      have hs : (d+1:ℝ)*h ≤ r := by
        simpa only [mul_comm] using (le_div_iff₀ (by positivity : (0:ℝ) < d+1)).mp hsmall
      nlinarith
    rw [hz,mul_zero]

end Papers.arxiv_2610_02983
