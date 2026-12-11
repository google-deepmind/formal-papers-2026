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

public import Papers.arxiv_2610_02983.Spatial.CartesianKuhnErrorAssembly
public import Papers.arxiv_2610_02983.Spatial.BoxAllowedComparison

/-! Appendix B.2: the actual moment reconstruction has the full allowed-weight
h² value/gradient estimate for every original H²∩H¹₀ state. Constants precede
all grids, time weights, powers, signs, times and states. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates (d + 1))}

private theorem cartesianPatch_weight_anchor
    (ρ : SpatialProfile (volume.restrict S)) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ x ∈ closure S, ∀ y ∈ closure S, |ρ.value x - ρ.value y| ≤ L * dist x y)
    (o δ : Fin (d + 1) → ℝ) (hδ : ∀ j, 0 < δ j) (N : Fin (d + 1) → ℕ)
    (hTS : openCoordinateBox o (fun j => o j + (N j : ℝ) * δ j) ⊆ S)
    (i : CartesianCellIndex N) (h : ℝ) (hh : 0 < h) (hupper : ∀ j, δ j ≤ h)
    (w : TimeWeight) (τ t η : ℝ) (hη : |η| = 1) (hm : h * w.q t ≤ 1) :
    let σ := (ρ.scaled η).multiplier w τ t
    let W := Real.exp (L*(d+1:ℕ)*5)
    ∃ y, ∀ᵐ x ∂volume.restrict (cartesianClippedPatch o δ N i),
      |σ.value x| ≤ W*σ.value y ∧ σ.value y ≤ W*|σ.value x| := by
  intro σ W
  let a := cartesianClippedPatchLower o δ N i
  let b := cartesianClippedPatchUpper o δ N i
  have hpos (j : Fin (d+1)) : a j < b j := by
    have hb := (cartesianClippedPatch_width_bounds o δ hδ N i j).1
    change δ j ≤ b j-a j at hb
    exact sub_pos.mp ((hδ j).trans_le hb)
  have hBS : openCoordinateBox a b ⊆ S := by
    rw [← cartesianClippedPatch_eq_box]
    exact (cartesianClippedPatch_subset_domain o δ N i).trans hTS
  have hwidth (j : Fin (d+1)) : b j-a j ≤ 5*h :=
    (cartesianClippedPatch_width_bounds o δ hδ N i j).2.trans (mul_le_mul_of_nonneg_left (hupper j)
        (by norm_num))
  obtain ⟨y, hy⟩ := openCoordinateBox_nonempty a b hpos
  refine ⟨y, ?_⟩
  rw [cartesianClippedPatch_eq_box]
  filter_upwards [ae_restrict_mem (openCoordinateBox_isOpen a b).measurableSet] with x hx
  exact allowedWeight_box_comparison ρ L 5 hL (by norm_num) hLip a b hpos hBS h hh hwidth
    w τ t η hη hm hx hy

theorem allowed_weight_cartesianKuhn_h2_error
    (hS : IsOpen S) (hc : Convex ℝ S) (hcompact : IsCompact (closure S))
    (ρ : SpatialProfile (volume.restrict S)) (hρ : ContDiffOn ℝ 1 ρ.value (closure S))
    (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ C > 0, ∀ (o δ : Fin (d+1) → ℝ) (hδ : ∀ j, 0 < δ j) (N : Fin (d+1) → ℕ)
      (hTS : openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j) ⊆ S) (h : ℝ),
      0 < h → (∀ j, h/κ ≤ δ j) → (∀ j, δ j ≤ h) →
      ∀ (w : TimeWeight) (τ t η : ℝ), |η|=1 → h*w.q t ≤ 1 →
      ∀ u : WeakSobolevJet (d+1) 2
        (volume.restrict (openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j)))
        (openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j)),
      WeakSobolevJet.value u ∈ dirichletSubspace (openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j)) →
      let σ := (((ρ.scaled η).multiplier w τ t).onSubdomain hTS)
      let e := cartesianKuhnErrorJet o δ hδ N (WeakSobolevJet.truncate (by omega : 1 ≤ 2) u)
      σ.seminorm (WeakSobolevJet.value e)+h*σ.seminorm (WeakSobolevJet.field 1 e) ≤
        C*h^2*σ.seminorm (WeakSobolevJet.field 2 u) := by
  have profile := smooth_profile_lipschitz hS hc hcompact hρ
  let L := profile.choose
  let W := Real.exp (L*(d+1:ℕ)*5)
  have localBound := cartesianKuhn_h2_weighted_local_error d κ W hκ (Real.exp_pos _)
  let A := localBound.choose
  have hA : 0 < A := localBound.choose_spec.1
  let M : ℕ := 5^(d+1)*(d+1).factorial
  refine ⟨Real.sqrt (2*(M:ℝ))*A, by dsimp only [M]; positivity, ?_⟩
  intro o δ hδ N hTS h hh hlower hupper w τ t η hη hm u hu σ e
  apply cartesianKuhn_error_assembly o δ hδ N A h hA.le hh.le σ e (WeakSobolevJet.field 2 u)
  intro i
  have anchor := cartesianPatch_weight_anchor ρ L (zero_le_one.trans profile.choose_spec.1)
    profile.choose_spec.2 o δ hδ N hTS i h hh hupper w τ t η hη hm
  exact localBound.choose_spec.2 o δ hδ N i h hh hlower hupper σ (σ.value anchor.choose)
    (ρ.scaled_multiplier_pos η w τ t anchor.choose) anchor.choose_spec u hu

/-- The paper's B.2 inequality, with the actual L² difference and the actual
weak-gradient difference written explicitly. -/
theorem allowed_weight_cartesianKuhn_approximation
    (hS : IsOpen S) (hc : Convex ℝ S) (hcompact : IsCompact (closure S))
    (ρ : SpatialProfile (volume.restrict S)) (hρ : ContDiffOn ℝ 1 ρ.value (closure S))
    (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ C > 0, ∀ (o δ : Fin (d+1) → ℝ) (hδ : ∀ j, 0 < δ j) (N : Fin (d+1) → ℕ)
      (hTS : openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j) ⊆ S) (h : ℝ),
      0 < h → (∀ j, h/κ ≤ δ j) → (∀ j, δ j ≤ h) →
      ∀ (w : TimeWeight) (τ t η : ℝ), |η|=1 → h*w.q t ≤ 1 →
      ∀ u : WeakSobolevJet (d+1) 2
        (volume.restrict (openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j)))
        (openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j)),
      WeakSobolevJet.value u ∈ dirichletSubspace (openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j)) →
      let σ := (((ρ.scaled η).multiplier w τ t).onSubdomain hTS)
      σ.seminorm (WeakSobolevJet.value u-cartesianKuhnProjectionLp o δ hδ N
          (WeakSobolevJet.value u))+
        h*σ.seminorm (WeakSobolevJet.field ⟨1,by omega⟩ u-
          WeakSobolevJet.field ⟨1,by omega⟩
            (cartesianKuhnProjectionJet o δ hδ N (WeakSobolevJet.value u))) ≤
        C*h^2*σ.seminorm (WeakSobolevJet.field 2 u) := by
  have bound := allowed_weight_cartesianKuhn_h2_error hS hc hcompact ρ hρ κ hκ
  refine ⟨bound.choose, bound.choose_spec.1, ?_⟩
  intro o δ hδ N hTS h hh hlower hupper w τ t η hη hm u hu σ
  let U := WeakSobolevJet.truncate (by decide : 1 ≤ 2) u
  let P := cartesianKuhnProjectionJet o δ hδ N (WeakSobolevJet.value u)
  have hv : WeakSobolevJet.value (cartesianKuhnErrorJet o δ hδ N U) =
      WeakSobolevJet.value u-cartesianKuhnProjectionLp o δ hδ N (WeakSobolevJet.value u) :=
    (map_sub WeakSobolevJet.value U P).trans (congrArg
      (fun v => WeakSobolevJet.value u - v) (cartesianKuhnProjectionJet_value o δ hδ N _))
  have hg := map_sub (WeakSobolevJet.field 1) U P
  have lhs := congrArg₂ (fun x y : ℝ => x + h*y) (congrArg σ.seminorm hv) (congrArg σ.seminorm hg)
  exact lhs.symm.trans_le (bound.choose_spec.2 o δ hδ N hTS h hh hlower hupper w τ t η hη hm u hu)

end Papers.arxiv_2610_02983
