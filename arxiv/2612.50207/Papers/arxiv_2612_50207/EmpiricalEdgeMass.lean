/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.LocalEdgeCountBasis
import Mathlib.Tactic

/-! # Empirical spectral mass near the limiting edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix SphericalDesign

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q

/-- If the leading root is within `r` of `e`, every mode tested within `2*r` of
`e` is within `4*r` of the leading root. The local count then bounds the mass
of these modes, in any ordered ridge eigenbasis, since each trace weight is at most one. -/
theorem empiricalEdgeMass_le_of_selectedLocalEdgeCount (n : ℕ) (S : Matrix I I ℝ) (x y : ℝ)
    (dim : 0 < Fintype.card I) (hn : 0 < n) (hS : S.PosSemidef) (hx : 0 < x) (hy : 0 < y)
    {η R₀ K ε e r : ℝ} (hη : 0 < η) (hηr : η ≤ r) (hr : 0 < r) (houter : 8*r ≤ R₀)
    (hK : 0 ≤ K) (hc : HasLocalEdgeCount n (fun j ↦ selectedRidgeRoot x y j S)
      (selectedRidgeRoot x y ⟨0,dim⟩ S) η R₀ 2 K ((n:ℝ)^ε))
    (hse : |selectedRidgeRoot x y ⟨0,dim⟩ S-e| ≤ r)
    (f : ℝ → ℝ) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (hoff : ∀ z, 2*r < |z-e| → f z = 0)
    (F : OrderedPencilBasis (ridgeCrossMatrix S) (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y)) :
    (n:ℝ)⁻¹ * (∑ i, (edgeModeWeight S (F.basis i)).trace * f (F.root i)) ≤
      64*K*(r*Real.sqrt r)+(n:ℝ)^(ε-1) := by
  classical
  let s := F.root ⟨0,dim⟩
  have hroot : F.root = fun j ↦ selectedRidgeRoot x y j S := by
    obtain ⟨D, hD, _⟩ := selectedRidgeBasis_spec S hS hx hy
    exact (F.root_eq D).trans (funext hD)
  have hsr : |s-e| ≤ r := by simpa only [s,hroot] using hse
  have hlocal := (F.hasLocalEdgeCount_iff_selected hS hx hy dim n η R₀ 2 K ((n:ℝ)^ε)).mpr hc
  obtain ⟨center,G,hs,hcount⟩ := hlocal
  have below (i) : F.root i ≤ s :=
    F.decreasing (show (⟨0,dim⟩ : Fin _) ≤ i from Nat.zero_le _)
  have hnum := G.gap_count_le n F.root hη hK below hs hcount
    (hηr.trans (by linarith only [hr] : r ≤ 4*r)) (show 2*(4*r) ≤ R₀ by linarith)
  let T := Finset.univ.filter fun i ↦ s-F.root i ≤ 4*r
  let w := fun i ↦ (edgeModeWeight S (F.basis i)).trace * f (F.root i)
  have hsum : ∑ i, w i = ∑ i ∈ T, w i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ T)
    intro i _ hi
    have hfar : 2*r < |F.root i-e| := by
      by_contra! h
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [(abs_le.mp hsr).2,
        (abs_le.mp h).1]⟩)
    simp only [w,hoff _ hfar,mul_zero]
  have hmass : ∑ i, w i ≤ (T.card:ℝ) := calc
    _ = _ := hsum
    _ ≤ ∑ i ∈ T, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact (mul_le_mul_of_nonneg_right (ordered_edgeModeWeight_bounds hS hx.le hy.le F i).2
        (hf _).1).trans (by simpa only [one_mul] using (hf (F.root i)).2)
    _ = _ := by simp
  apply (mul_le_mul_of_nonneg_left (hmass.trans hnum) (show 0 ≤ (n:ℝ)⁻¹ by positivity)).trans_eq
  rw [Real.rpow_sub_one (by exact_mod_cast hn.ne') ε,Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ))]
  norm_num
  field_simp
  ring

end Papers.arxiv_2612_50207
