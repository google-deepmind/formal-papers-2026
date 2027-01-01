/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.VolumePolynomial.BinarySemialgebraic
public import Papers.HeineShephard.Five.RationalHull

/-!
# Rational binary realizations

In the two-body construction the common scale involves a real root.
A single determinant-one diagonal change of coordinates puts its entire
$d$-th power on one axis. This works unchanged at the ends of the support.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.VolumePolynomials
open AxisSimplex BinarySequences SimplexCoordinates Comparison

variable {d : ℕ}

theorem rational_axisBody (a : Fin d → ℚ) :
    RationalHull (axisBody (fun i => (a i : ℝ)) : Set (Space d)) := by
  have hs : RationalHull (simplex d) := by
    refine ⟨_, Set.finite_range _, ?_, simplex_eq_convexHull d⟩
    rintro _ ⟨j, rfl⟩
    cases j using Fin.cases with
    | zero => exact RationalVector.zero
    | succ j =>
      intro i
      exact ⟨if i = j then 1 else 0, by simp [vertex, Pi.single_apply, apply_ite Rat.cast]⟩
  apply hs.image (diagonalMap (fun i => (a i : ℝ))).toLinearMap
  intro x hx i
  obtain ⟨q, hq⟩ := hx i
  exact ⟨a i * q, by simp [hq]⟩

namespace BinarySimplex

/-- Rational data satisfying Shephard’s criterion have rational axes, even for the zero form. -/
theorem rational_axes (hd : 0 < d) {b : ℕ → ℚ}
    (hc : Criterion d (fun i => (b i : ℝ))) :
    ∃ x y : Fin d → ℚ, BinarySimplex.Realizes d (fun i => (b i : ℝ))
      (axisBody (fun i => (x i : ℝ))) (axisBody (fun i => (y i : ℝ))) := by
  let a := fun i => (b i : ℝ)
  by_cases hz : ∀ i ≤ d, a i = 0
  · exact ⟨0, 0, by simpa using zero_axis_realization hd hz⟩
  have hne : ∃ i ≤ d, a i ≠ 0 := by simpa only [not_forall, exists_prop] using hz
  obtain ⟨h⟩ := intervalSupport_of_criterion hc hne
  let C := commonScale d (a h.left)
  have ha := h.positive _ le_rfl h.left_le_right
  have hC : 0 < C := commonScale_pos ha
  let k := fun i : Fin d => if i = ⟨0, hd⟩ then (d.factorial : ℚ) * b h.left else 1
  let f := fun i : Fin d => (k i : ℝ) / C
  have hf : ∏ i, f i = 1 := by
    have hk : ∏ i, (k i : ℝ) = C ^ d := by
      rw [show C ^ d = _ from commonScale_pow hd ha.le]
      simp [k, apply_ite Rat.cast, a]
    simp only [f, Finset.prod_div_distrib, hk, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, div_self (pow_ne_zero _ hC.ne')]
  let x := fun i : Fin d => k i * if d - i.val ≤ h.left then 0 else 1
  let y := fun i : Fin d => if d - i.val ≤ h.left then k i
    else if d - i.val ≤ h.right then k i * (b (d - i.val) / b (d - i.val - 1)) else 0
  have hx : axisBody (fun i => (x i : ℝ)) =
      mapBody (diagonalMap f) (axisBody (leftAxes d h.left C 0)) := by
    rw [map_axisBody]
    congr 1
    funext j
    simp [leftAxes, x, f, apply_ite Rat.cast, div_mul_cancel₀ _ hC.ne']
  have hy : axisBody (fun i => (y i : ℝ)) =
      mapBody (diagonalMap f) (axisBody (rightAxes d h.left h.right C a 0)) := by
    rw [map_axisBody]
    congr 1
    funext j
    simp only [rightAxes, y, f, a]
    split_ifs <;> simp [← mul_assoc, div_mul_cancel₀ _ hC.ne']
  refine ⟨x, y, ?_⟩
  intro t s ht hs
  rw [hx, hy, ← mapBody_smul, ← mapBody_smul, ← mapBody_add, bodyVolume_map,
    det_diagonalMap, hf, abs_one, one_mul]
  exact boundary_axis_realization hd h hc t s ht hs

end BinarySimplex

/-- Section 6, opening observation for binary polynomials in ordinary coordinates. -/
theorem rational_binary_simplices (hd : 0 < d) (c : MultiIndex 2 d → ℚ)
    (hc : (fun i => (c i : ℝ)) ∈ VolumeLocus 2 d) :
    ∃ x y : Fin d → ℚ,
      Realizes ![axisBody (fun i => (x i : ℝ)), axisBody (fun i => (y i : ℝ))]
        (fun i => (c i : ℝ)) := by
  let b := fun i : ℕ =>
    if hi : i ≤ d then c (binaryIndex d ⟨i, Nat.lt_succ_of_le hi⟩) / d.choose i else 0
  have hb : binaryNormalizedSequence (fun i => (c i : ℝ)) = fun i => (b i : ℝ) := by
    funext i
    simp only [binaryNormalizedSequence, b]
    split <;> simp
  have h := (twoBody_realizable_iff hd _).mp hc
  rw [hb] at h
  obtain ⟨x, y, hxy⟩ := BinarySimplex.rational_axes hd h
  refine ⟨x, y, (realizes_binary_iff _ _).mpr ?_⟩
  rw [hb]
  exact hxy

end Papers.HeineShephard.VolumePolynomials

end
