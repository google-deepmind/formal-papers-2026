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

public import Papers.HeineShephard.Approximation.BodyCoefficients
public import Papers.HeineShephard.Five.GridHulls
public import Papers.HeineShephard.Five.Identity
public import Papers.HeineShephard.Five.Majorization
public import Papers.HeineShephard.Five.Refinement
public import Papers.HeineShephard.Two.Normalization

/-!
# The comparison levels of Proposition 5.2

The witnesses include the width-normalized tuple and a single comparison
for its fan. In particular there is no condition on the actual volume of
the sum. Applying the comparison twice to cubes bounds the width from
both sides.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials BodySupport CoeffSpace MeasureTheory
open Approximation
open scoped Pointwise

variable {n d s t : ℕ} {K : Fin n → Body d} {c : Coefficients n d}

/-- Equation (2.1), with the width denominator cleared. -/
def InnerCube (K : Fin n → Body d) : Prop :=
  widthSum (∑ i, K i) • coordinateCube d ≤ (4 * (d : ℝ)^2) • (∑ i, K i)

/-- The conditions imposed on a witness in §5.2. -/
structure Witness (Q : Fan d) (K : Fin n → Body d) (c : Coefficients n d) : Prop where
  /-- Nonnegative coefficients of sum one. -/
  simplex : InSimplex c
  /-- Each summand contains the origin. -/
  zero : ∀ i, (0 : Space d) ∈ K i
  /-- The sum contains the designated inner cube. -/
  inner : InnerCube K
  /-- Equation (5.4) for all test polytopes. -/
  comparison : HasComparison Q K c

/-- The set E_s, indexed by a positive integer s as in the paper. -/
def level (n d : ℕ) {s : ℕ} (hs : 0 < s) : Set (Coefficients n d) :=
  {c | ∃ K : Fin n → Body d, Witness (gridFan d hs) K c}

theorem normalized_subset_level (hd : 0 < d) (hs : 0 < s) : Normalized n d ⊆ level n d hs := by
  intro c hc
  obtain ⟨hsim, K, hK⟩ := mem_normalized.mp hc
  have hh : 0 < bodyVolume (∑ i, K i) := by
    rw [← hK.sum_coefficients, hsim.2]
    exact one_pos
  have ha := ((∑ i, K i : Body d).convex.addHaar_pos_iff_affineSpan_eq_top
    (μ := volume)).mp (ENNReal.toReal_pos_iff.mp hh).1
  obtain ⟨L, hl, h0, hin, _⟩ := realizes_normalized_width hd hK ha
  exact ⟨L, hsim, h0, hin, hl.eq_coefficientMap.symm ▸ (gridFan d hs).hasComparison hd L⟩

theorem level_antitone (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t) :
    level n d ht ⊆ level n d hs := by
  rintro c ⟨K, h⟩
  exact ⟨K, h.simplex, h.zero, h.inner, h.comparison.restrict (gridFan_refines hs ht hst)⟩

theorem cube_mono {r t : ℝ} (hr : 0 ≤ r) (ht : r ≤ t) :
    r • coordinateCube d ≤ t • coordinateCube d := by
  change (⟨r, hr⟩ : NNReal) • coordinateCube d ≤ (⟨t, hr.trans ht⟩ : NNReal) • coordinateCube d
  exact (coordinateCube d).smul_le_of_le (zero_mem_coordinateCube d) ht

theorem widthSum_sum (K : Fin n → Body d) : widthSum (∑ i, K i) = ∑ i, widthSum (K i) := by
  have hz : widthSum (0 : Body d) = 0 := by
    simpa only [body_zero_smul, zero_mul] using
      widthSum_smul (coordinateCube d) (le_refl (0 : ℝ))
  exact map_sum (⟨⟨widthSum, hz⟩, widthSum_add⟩ : Body d →+ ℝ) K _

theorem Witness.width_bounds {hs : 0 < s} (h : Witness (gridFan d hs) K c) (hd : 0 < d) :
    1 / 2 ≤ widthSum (∑ i, K i) ∧ widthSum (∑ i, K i) ≤ 2 * (d : ℝ)^2 := by
  let S := ∑ i, K i
  let r := 4 * (d : ℝ)^2
  have hr : 0 < r := by unfold r; positivity
  have hz : (0 : Space d) ∈ S := (mem_sum_body K _).mpr ⟨0, h.zero, by simp⟩
  have hw := widthSum_nonneg S
  have hin : (widthSum S / r) • coordinateCube d ≤ S := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, he⟩ := h.inner (show widthSum S • x ∈ widthSum S • coordinateCube d
      from ⟨x, hx, rfl⟩)
    change (widthSum S / r) • x ∈ S
    rw [div_eq_inv_mul, ← smul_smul, ← he, inv_smul_smul₀ hr.ne']
    exact hy
  have hhi := h.comparison.upper (x := fun _ => 1) (fun _ => zero_le_one)
    ((cube_test hs).smul hw) (by rw [weightedSum_one]; exact le_widthSum_cube hz)
  have hlo := h.comparison.lower (x := fun _ => 1) (fun _ => zero_le_one)
    ((cube_test hs).smul (div_nonneg hw hr.le)) (by rw [weightedSum_one]; exact hin)
  rw [evaluate_one, h.simplex.2, bodyVolume_smul _ hw, coordinateCube_volume, ← mul_pow] at hhi
  rw [evaluate_one, h.simplex.2, bodyVolume_smul _ (div_nonneg hw hr.le),
    coordinateCube_volume, ← mul_pow] at hlo
  have h1 := (pow_le_pow_iff_left₀ zero_le_one (by positivity) hd.ne').mp
    ((one_pow d).trans_le hhi)
  have h2 := (pow_le_pow_iff_left₀ (by positivity) zero_le_one hd.ne').mp
    (hlo.trans_eq (one_pow d).symm)
  rw [div_mul_eq_mul_div, div_le_iff₀ hr] at h2
  change 1 / 2 ≤ widthSum S ∧ widthSum S ≤ _
  unfold r at h2
  constructor <;> linarith

theorem Witness.width_le {hs : 0 < s} (h : Witness (gridFan d hs) K c) (hd : 0 < d)
    (i : Fin n) : widthSum (K i) ≤ 2 * (d : ℝ)^2 :=
  (widthSum_mono (body_le_sum_of_zero_mem K h.zero i)).trans (h.width_bounds hd).2

private theorem closed_inner (n d : ℕ) : IsClosed {K : Fin n → Body d | InnerCube K} := by
  let S := fun K : Fin n → Body d => ∑ i, K i
  have hS : Continuous S := continuous_finsetSum _ fun i _ => continuous_apply i
  let r := 4 * (d : ℝ)^2
  have hr : 0 ≤ r := by unfold r; positivity
  have he : {K : Fin n → Body d | InnerCube K} = ⋂ u : Normal d,
      {K | widthSum (S K) * support (coordinateCube d) u ≤ r * support (S K) u} := by
    ext K
    rw [Set.mem_iInter]
    constructor
    · intro h u
      change widthSum (S K) * _ ≤ _
      rw [← support_smul _ _ (widthSum_nonneg (S K)), ← support_smul _ _ hr]
      exact support_le _ _ fun _ hx => le_support _ _ (h hx)
    · intro h x hx
      apply (mem_iff_le_support _).mpr
      intro u
      rw [support_smul _ _ hr]
      exact (le_support _ u hx).trans ((support_smul _ _ (widthSum_nonneg (S K))).trans_le (h u))
  rw [he]
  refine isClosed_iInter fun u => isClosed_le
    (((continuous_widthSum d).comp hS).mul continuous_const) (continuous_const.mul ?_)
  exact continuous_pair_support.comp (hS.prodMk continuous_const)

/-- Compactness of the literal comparison level, including the existential
quantifier over tuples of compact convex sets. -/
theorem level_compact (n : ℕ) (hd : 0 < d) (hs : 0 < s) : IsCompact (level n d hs) := by
  let B := ((2 * (d : ℝ)^2) • coordinateCube d : Body d)
  let D := {c : Coefficients n d | InSimplex c}
  have hD : IsCompact D := by
    refine (isCompact_Icc (a := (0 : Coefficients n d)) (b := 1)).of_isClosed_subset ?_
      (fun _ h => ⟨h.1, h.coord_le_one⟩)
    simp only [D, InSimplex, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_coefficientSum n d) continuous_const)
  let W := {z : (Fin n → Body d) × Coefficients n d | Witness (gridFan d hs) z.1 z.2}
  have hw : IsCompact W := by
    have h := (isCompact_boundedTuples n d B.isCompact).prod hD
    convert ((h.inter_right ((closed_inner n d).preimage continuous_fst)).inter_right
      (isClosed_comparison (gridFan d hs) n)) using 1
    ext z
    constructor
    · intro hz
      have hh : Witness (gridFan d hs) z.1 z.2 := hz
      refine ⟨⟨⟨fun i => ⟨hh.zero i, (le_widthSum_cube (hh.zero i)).trans
        (cube_mono (widthSum_nonneg _) (hh.width_le hd i))⟩, hh.simplex⟩, hh.inner⟩,
        ?_, hh.comparison⟩
      change 0 ≤ evaluate z.2 (fun _ => 1)
      rw [evaluate_one, hh.simplex.2]
      exact zero_le_one
    · rintro ⟨⟨⟨hk, hc⟩, hi⟩, _, he⟩
      exact ⟨hc, fun i => (hk i).1, hi, he⟩
  have he : level n d hs = Prod.snd '' W := by
    ext c
    exact ⟨fun ⟨K, h⟩ => ⟨(K, c), h, rfl⟩, fun ⟨z, h, hz⟩ => hz ▸ ⟨z.1, h⟩⟩
  rw [he]
  exact hw.image continuous_snd

end Papers.HeineShephard.Comparison

end
