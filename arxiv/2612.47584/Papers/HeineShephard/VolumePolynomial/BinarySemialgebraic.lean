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

public import Papers.HeineShephard.VolumePolynomial.BinarySimplexRealization
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.HigherLiftCoefficients
public import Papers.HeineShephard.VolumePolynomial.PolyhedralBasis
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

namespace Papers.HeineShephard

@[expose] public section BinaryBoundarySequences

noncomputable section

/-!
# Positive approximation of every allowed binary zero pattern

The support interval is derived from the separated-index inequalities. The
padding covers indices outside the support. Its ratios are proved to be ordered for
all sufficiently small positive parameters, including a support consisting
of a single coefficient.
-/

open Set Filter
open scoped BigOperators Topology

namespace VolumePolynomials.BinarySimplex

open BinarySequences

/-- Nonempty interval of positive entries with all other entries through degree d zero. -/
structure IntervalSupport (d : ℕ) (a : ℕ → ℝ) where
  /-- First index of the positive support interval. -/
  left : ℕ
  /-- Last index of the positive support interval. -/
  right : ℕ
  left_le_right : left ≤ right
  right_le_degree : right ≤ d
  positive : ∀ i, left ≤ i → i ≤ right → 0 < a i
  vanishes : ∀ i ≤ d, (i < left ∨ right < i) → a i = 0

theorem intervalSupport_of_criterion {d : ℕ} {a : ℕ → ℝ}
    (hc : Criterion d a) (hne : ∃ i ≤ d, a i ≠ 0) : Nonempty (IntervalSupport d a) := by
  classical
  let S := (Finset.range (d + 1)).filter (fun i => 0 < a i)
  have hS : S.Nonempty := by
    obtain ⟨i, hid, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      lt_of_le_of_ne (hc.1 i hid) (Ne.symm hi)⟩⟩
  let l := S.min' hS
  let r := S.max' hS
  have hlS : l ∈ S := Finset.min'_mem S hS
  have hrS : r ∈ S := Finset.max'_mem S hS
  have hlr : l ≤ r := Finset.min'_le_max' S hS
  have hrd : r ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hrS).1)
  have hlpos : 0 < a l := (Finset.mem_filter.mp hlS).2
  have hrpos : 0 < a r := (Finset.mem_filter.mp hrS).2
  refine ⟨⟨l, r, hlr, hrd, ?_, ?_⟩⟩
  · intro i hli hir
    exact hc.noInternalZeros l i r hli hir hrd hlpos hrpos
  · intro i hid hout
    apply le_antisymm _ (hc.1 i hid)
    apply le_of_not_gt
    intro hipos
    have hiS : i ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hipos⟩
    have hli : l ≤ i := Finset.min'_le S i hiS
    have hir : i ≤ r := Finset.le_max' S i hiS
    rcases hout with h | h <;> omega

/-- Extend the positive block by geometric tails with ratio ε on both sides. -/
def padded (a : ℕ → ℝ) (l r : ℕ) (eps : ℝ) (i : ℕ) : ℝ :=
  if i < l then a l * eps ^ (l - i)
  else if r < i then a r * eps ^ (i - r)
  else a i

theorem padded_eq_left (a : ℕ → ℝ) {l r i : ℕ} (hlr : l ≤ r) (hi : i ≤ l) (eps : ℝ) :
    padded a l r eps i = a l * eps ^ (l - i) := by
  by_cases hil : i < l
  · simp only [padded, ite_eq_left hil]
  · have heq : i = l := by omega
    subst i
    simp [padded, not_lt_of_ge hlr]

theorem padded_eq_right (a : ℕ → ℝ) {l r i : ℕ} (hlr : l ≤ r) (hi : r ≤ i) (eps : ℝ) :
    padded a l r eps i = a r * eps ^ (i - r) := by
  by_cases hri : r < i
  · simp only [padded, ite_eq_right (by omega : ¬i < l), ite_eq_left hri]
  · have heq : i = r := by omega
    subst i
    simp [padded, not_lt_of_ge hlr]

theorem padded_eq_middle (a : ℕ → ℝ) {l r i : ℕ}
    (hli : l ≤ i) (hir : i ≤ r) (eps : ℝ) : padded a l r eps i = a i := by
  simp only [padded, ite_eq_right (not_lt_of_ge hli), ite_eq_right (not_lt_of_ge hir)]

theorem IntervalSupport.padded_pos {d : ℕ} {a : ℕ → ℝ} (h : IntervalSupport d a)
    {eps : ℝ} (heps : 0 < eps) : ∀ i ≤ d, 0 < padded a h.left h.right eps i := by
  intro i hid
  by_cases hil : i < h.left
  · rw [padded_eq_left a h.left_le_right hil.le]
    exact mul_pos (h.positive _ le_rfl h.left_le_right) (pow_pos heps _)
  by_cases hri : h.right < i
  · rw [padded_eq_right a h.left_le_right hri.le]
    exact mul_pos (h.positive _ h.left_le_right le_rfl) (pow_pos heps _)
  rw [padded_eq_middle a (by omega) (by omega)]
  exact h.positive i (by omega) (by omega)

theorem padded_ratio_left {a : ℕ → ℝ} {l r i : ℕ} (hlr : l ≤ r)
    (ha : 0 < a l) (hi : i < l) {eps : ℝ} (heps : 0 < eps) :
    padded a l r eps (i + 1) / padded a l r eps i = 1 / eps := by
  rw [padded_eq_left a hlr (by omega), padded_eq_left a hlr hi.le]
  have hpow : l - i = (l - (i + 1)) + 1 := by omega
  rw [hpow, pow_succ]
  field_simp [ha.ne', heps.ne', pow_ne_zero _ heps.ne']

theorem padded_ratio_middle (a : ℕ → ℝ) {l r i : ℕ}
    (hli : l ≤ i) (hir : i < r) (eps : ℝ) :
    padded a l r eps (i + 1) / padded a l r eps i = a (i + 1) / a i := by
  rw [padded_eq_middle a (by omega) (by omega), padded_eq_middle a hli hir.le]

theorem padded_ratio_right {a : ℕ → ℝ} {l r i : ℕ} (hlr : l ≤ r)
    (ha : 0 < a r) (hi : r ≤ i) {eps : ℝ} (heps : 0 < eps) :
    padded a l r eps (i + 1) / padded a l r eps i = eps := by
  rw [padded_eq_right a hlr (by omega), padded_eq_right a hlr hi]
  have hpow : i + 1 - r = (i - r) + 1 := by omega
  rw [hpow, pow_succ]
  field_simp [ha.ne', heps.ne', pow_ne_zero _ heps.ne']

theorem padded_decreasingRatios {d : ℕ} {a : ℕ → ℝ} (h : IntervalSupport d a)
    (hc : Criterion d a) {eps : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1)
    (hsmall : ∀ i : ℕ, h.left ≤ i → i < h.right →
      eps ≤ a (i + 1) / a i ∧ a (i + 1) / a i ≤ 1 / eps) :
    DecreasingRatios d (padded a h.left h.right eps) := by
  intro i j hij hjd
  have hrd := h.right_le_degree
  have hlpos := h.positive h.left le_rfl h.left_le_right
  have hrpos := h.positive h.right h.left_le_right le_rfl
  by_cases hjl : j < h.left
  · rw [padded_ratio_left h.left_le_right hlpos hjl heps,
      padded_ratio_left h.left_le_right hlpos (by omega) heps]
  by_cases hri : h.right ≤ i
  · rw [padded_ratio_right h.left_le_right hrpos hri heps,
      padded_ratio_right h.left_le_right hrpos (by omega) heps]
  by_cases hil : i < h.left
  · rw [padded_ratio_left h.left_le_right hlpos hil heps]
    by_cases hjr : j < h.right
    · rw [padded_ratio_middle a (by omega) hjr]
      exact (hsmall j (by omega) hjr).2
    · rw [padded_ratio_right h.left_le_right hrpos (by omega) heps]
      apply (le_div_iff₀ heps).mpr
      nlinarith
  have hli : h.left ≤ i := by omega
  have hir : i < h.right := by omega
  rw [padded_ratio_middle a hli hir]
  by_cases hjr : j < h.right
  · rw [padded_ratio_middle a (by omega) hjr]
    exact ratios_antitone_on_interval h.positive
      (fun k hlk hkr => hc.adjacent (by omega) (by omega)) i j hli hij hjr
  · rw [padded_ratio_right h.left_le_right hrpos (by omega) heps]
    exact (hsmall i hli hir).1

theorem eventually_padding_bounds {d : ℕ} {a : ℕ → ℝ} (h : IntervalSupport d a) :
    ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ), 0 < eps ∧ eps ≤ 1 ∧
      ∀ i : ℕ, h.left ≤ i → i < h.right →
        eps ≤ a (i + 1) / a i ∧ a (i + 1) / a i ≤ 1 / eps := by
  have hfinite : ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ),
      ∀ i : Fin d, h.left ≤ i.val → i.val < h.right →
        eps ≤ a (i.val + 1) / a i.val ∧ a (i.val + 1) / a i.val ≤ 1 / eps := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hli : h.left ≤ i.val
    · by_cases hir : i.val < h.right
      · have hratio : 0 < a (i.val + 1) / a i.val :=
          div_pos (h.positive _ (by omega) (by omega)) (h.positive _ hli hir.le)
        filter_upwards [(eventually_lt_nhds hratio).filter_mono nhdsWithin_le_nhds,
          (eventually_lt_nhds (one_div_pos.mpr hratio)).filter_mono nhdsWithin_le_nhds,
          self_mem_nhdsWithin] with eps he1 he2 hepos
        intro _ _
        refine ⟨he1.le, (le_div_iff₀ hepos).mpr ?_⟩
        have hm := (lt_div_iff₀ hratio).mp he2
        nlinarith
      · exact Filter.Eventually.of_forall (fun _ _ hi => False.elim (hir hi))
    · exact Filter.Eventually.of_forall (fun _ hi _ => False.elim (hli hi))
  filter_upwards [hfinite, self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with eps hbounds heps heps1
  refine ⟨heps, heps1.le, ?_⟩
  intro i hli hir
  exact hbounds ⟨i, hir.trans_le h.right_le_degree⟩ hli hir

theorem eventually_padded_decreasingRatios {d : ℕ} {a : ℕ → ℝ}
    (h : IntervalSupport d a) (hc : Criterion d a) :
    ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ),
      DecreasingRatios d (padded a h.left h.right eps) := by
  filter_upwards [eventually_padding_bounds h] with eps heps
  exact padded_decreasingRatios h hc heps.1 heps.2.1 heps.2.2

theorem continuous_padded (a : ℕ → ℝ) (l r i : ℕ) :
    Continuous (fun eps : ℝ => padded a l r eps i) := by
  unfold padded
  split_ifs <;> fun_prop

theorem IntervalSupport.padded_zero {d : ℕ} {a : ℕ → ℝ} (h : IntervalSupport d a)
    {i : ℕ} (hi : i ≤ d) : padded a h.left h.right 0 i = a i := by
  by_cases hil : i < h.left
  · rw [padded_eq_left a h.left_le_right hil.le,
      zero_pow (by omega : h.left - i ≠ 0), mul_zero,
      h.vanishes i hi (Or.inl hil)]
  by_cases hri : h.right < i
  · rw [padded_eq_right a h.left_le_right hri.le,
      zero_pow (by omega : i - h.right ≠ 0), mul_zero,
      h.vanishes i hi (Or.inr hri)]
  exact padded_eq_middle a (by omega) (by omega) 0

theorem value_padded_tendsto {d : ℕ} {a : ℕ → ℝ} (h : IntervalSupport d a) (t s : ℝ) :
    Tendsto (fun eps : ℝ => value d (padded a h.left h.right eps) t s)
      (𝓝[>] (0 : ℝ)) (𝓝 (value d a t s)) := by
  have hc : Continuous (fun eps : ℝ => value d (padded a h.left h.right eps) t s) := by
    unfold value
    apply continuous_finsetSum
    intro i _
    exact (((continuous_padded a h.left h.right i).const_mul _).mul
      continuous_const).mul continuous_const
  have hz : value d (padded a h.left h.right 0) t s = value d a t s := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [h.padded_zero (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  simpa only [hz] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

end VolumePolynomials.BinarySimplex

end
end BinaryBoundarySequences

@[expose] public section BinaryBoundaryRealization

noncomputable section

/-!
# Degenerate simplex realizations

The two approximating simplices have axis lengths affine in the small
parameter. Setting the parameter to zero yields the possibly degenerate
simplices in Theorem 2.3. The volume identity passes to the limit for
every pair of nonnegative Minkowski weights.
-/

open Set MeasureTheory Filter
open scoped Pointwise BigOperators Topology

namespace VolumePolynomials.BinarySimplex

open AxisSimplex BinarySequences

/-- Axis lengths of the first simplex in the positive approximation of the binary data. -/
def leftAxes (d l : ℕ) (C eps : ℝ) (j : Fin d) : ℝ :=
  C * if d - j.val ≤ l then eps else 1

/-- Axis lengths of the second simplex incorporating the adjacent coefficient ratios. -/
def rightAxes (d l r : ℕ) (C : ℝ) (a : ℕ → ℝ) (eps : ℝ) (j : Fin d) : ℝ :=
  if d - j.val ≤ l then C
  else if d - j.val ≤ r then C * (a (d - j.val) / a (d - j.val - 1))
  else C * eps

theorem card_last_axes {d l : ℕ} (hl : l ≤ d) :
    (Finset.univ.filter (fun j : Fin d => d - j.val ≤ l)).card = l := by
  by_cases hl0 : l = 0
  · subst l
    have he : Finset.univ.filter (fun j : Fin d => d - j.val ≤ 0) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have h := (Finset.mem_filter.mp hj).2
      have hjlt := j.isLt
      omega
    simp only [he, Finset.card_empty]
  · have hlt : d - l < d := by omega
    let b : Fin d := ⟨d - l, hlt⟩
    have he : Finset.univ.filter (fun j : Fin d => d - j.val ≤ l) = Finset.Ici b := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
      change d - j.val ≤ l ↔ d - l ≤ j.val
      have hjlt := j.isLt
      omega
    rw [he, Fin.card_Ici]
    change d - (d - l) = l
    omega

theorem prod_leftAxes {d l : ℕ} (hl : l ≤ d) (C eps : ℝ) :
    ∏ j, leftAxes d l C eps j = C ^ d * eps ^ l := by
  simp only [leftAxes, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [← Finset.prod_filter, Finset.prod_const, card_last_axes hl]

theorem leftAxes_pos {d l : ℕ} {C eps : ℝ} (hC : 0 < C) (heps : 0 < eps) :
    ∀ j : Fin d, 0 < leftAxes d l C eps j := by
  intro j
  unfold leftAxes
  split_ifs <;> positivity

theorem rightAxes_eq_ratio {d : ℕ} {a : ℕ → ℝ} (h : IntervalSupport d a)
    {eps : ℝ} (heps : 0 < eps) (C : ℝ) (j : Fin d) :
    rightAxes d h.left h.right C a eps j =
      leftAxes d h.left C eps j * ratioAxes d (padded a h.left h.right eps) j := by
  have hjlt := j.isLt
  have hindex : d - j.val - 1 + 1 = d - j.val := by omega
  by_cases hjl : d - j.val ≤ h.left
  · have hr := padded_ratio_left h.left_le_right
      (h.positive _ le_rfl h.left_le_right) (i := d - j.val - 1) (by omega) heps
    rw [hindex] at hr
    simp only [rightAxes, leftAxes, ite_eq_left hjl, ratioAxes, hr]
    field_simp [heps.ne']
  · by_cases hjr : d - j.val ≤ h.right
    · have hr := padded_ratio_middle a (l := h.left) (r := h.right)
        (i := d - j.val - 1) (by omega) (by omega) eps
      rw [hindex] at hr
      simp only [rightAxes, leftAxes, ite_eq_right hjl, ite_eq_left hjr, ratioAxes, hr, mul_one]
    · have hr := padded_ratio_right h.left_le_right
        (h.positive _ h.left_le_right le_rfl) (i := d - j.val - 1) (by omega) heps
      rw [hindex] at hr
      simp only [rightAxes, leftAxes, ite_eq_right hjl, ite_eq_right hjr, ratioAxes, hr, mul_one]

theorem padded_axis_realization {d : ℕ} (hd : 0 < d) {a : ℕ → ℝ}
    (h : IntervalSupport d a) {eps : ℝ} (heps : 0 < eps)
    (hr : DecreasingRatios d (padded a h.left h.right eps)) :
    Realizes d (padded a h.left h.right eps)
      (axisBody (leftAxes d h.left (commonScale d (a h.left)) eps))
      (axisBody (rightAxes d h.left h.right (commonScale d (a h.left)) a eps)) := by
  let C := commonScale d (a h.left)
  have ha : 0 < a h.left := h.positive _ le_rfl h.left_le_right
  have hC : 0 < C := commonScale_pos ha
  have hprod : ∏ j, leftAxes d h.left C eps j =
      (d.factorial : ℝ) * padded a h.left h.right eps 0 := by
    rw [prod_leftAxes (h.left_le_right.trans h.right_le_degree), commonScale_pow hd ha.le,
      padded_eq_left a h.left_le_right (Nat.zero_le _), Nat.sub_zero]
    ring
  have hright : rightAxes d h.left h.right C a eps =
      fun j => leftAxes d h.left C eps j * ratioAxes d (padded a h.left h.right eps) j :=
    funext (rightAxes_eq_ratio h heps C)
  change Realizes d (padded a h.left h.right eps)
    (axisBody (leftAxes d h.left C eps)) (axisBody (rightAxes d h.left h.right C a eps))
  rw [hright]
  exact realizes_ratio_axes (h.padded_pos heps) hr _ (leftAxes_pos hC heps) hprod

theorem continuous_leftAxes (d l : ℕ) (C : ℝ) : Continuous (leftAxes d l C) := by
  apply continuous_pi
  intro j
  dsimp only [leftAxes]
  split_ifs <;> fun_prop

theorem continuous_rightAxes (d l r : ℕ) (C : ℝ) (a : ℕ → ℝ) :
    Continuous (rightAxes d l r C a) := by
  apply continuous_pi
  intro j
  dsimp only [rightAxes]
  split_ifs <;> fun_prop

/-- The axis construction works for any nonempty interval of support. -/
theorem boundary_axis_realization {d : ℕ} (hd : 0 < d) {a : ℕ → ℝ}
    (h : IntervalSupport d a) (hc : Criterion d a) :
    Realizes d a
      (axisBody (leftAxes d h.left (commonScale d (a h.left)) 0))
      (axisBody (rightAxes d h.left h.right (commonScale d (a h.left)) a 0)) := by
  let C := commonScale d (a h.left)
  intro t s ht hs
  have hleft : Tendsto (fun eps : ℝ => bodyVolume
      (t • axisBody (leftAxes d h.left C eps) +
        s • axisBody (rightAxes d h.left h.right C a eps)))
      (𝓝[>] (0 : ℝ)) (𝓝 (bodyVolume
      (t • axisBody (leftAxes d h.left C 0) +
        s • axisBody (rightAxes d h.left h.right C a 0)))) := by
    have hK := (continuous_axisBody d).comp' (continuous_leftAxes d h.left C)
    have hL := (continuous_axisBody d).comp' (continuous_rightAxes d h.left h.right C a)
    have hsum : Continuous (fun eps : ℝ =>
        t • axisBody (leftAxes d h.left C eps) +
          s • axisBody (rightAxes d h.left h.right C a eps)) :=
      (hK.fun_const_smul t).fun_add (hL.fun_const_smul s)
    have hc : Continuous (fun eps : ℝ => bodyVolume
        (t • axisBody (leftAxes d h.left C eps) +
          s • axisBody (rightAxes d h.left h.right C a eps))) :=
      (continuous_bodyVolume d).comp hsum
    exact (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hright := value_padded_tendsto h t s
  have heq : (fun eps : ℝ => bodyVolume
      (t • axisBody (leftAxes d h.left C eps) +
        s • axisBody (rightAxes d h.left h.right C a eps)))
      =ᶠ[𝓝[>] (0 : ℝ)] fun eps => value d (padded a h.left h.right eps) t s := by
    filter_upwards [eventually_padded_decreasingRatios h hc, self_mem_nhdsWithin]
      with eps hrat heps
    exact padded_axis_realization hd h heps hrat t s ht hs
  exact tendsto_nhds_unique hleft (hright.congr' heq.symm)

theorem boundary_axes_nonnegative {d : ℕ} {a : ℕ → ℝ}
    (h : IntervalSupport d a) {C : ℝ} (hC : 0 ≤ C) :
    (∀ j : Fin d, 0 ≤ leftAxes d h.left C 0 j) ∧
      (∀ j : Fin d, 0 ≤ rightAxes d h.left h.right C a 0 j) := by
  constructor
  · intro j
    unfold leftAxes
    split_ifs <;> positivity
  · intro j
    unfold rightAxes
    split_ifs with hjl hjr
    · exact hC
    · have hjlt := j.isLt
      exact mul_nonneg hC (div_nonneg
        (h.positive _ (by omega) hjr).le (h.positive _ (by omega) (by omega)).le)
    · simp only [mul_zero, le_refl]

/-- Sufficiency in Theorem 2.3. Two coordinate simplices realize every
admissible sequence, including the zero sequence. -/
theorem exists_axis_realization {d : ℕ} (hd : 0 < d) {a : ℕ → ℝ}
    (hc : Criterion d a) :
    ∃ k lam : Fin d → ℝ, (∀ i, 0 ≤ k i) ∧ (∀ i, 0 ≤ lam i) ∧
      Realizes d a (axisBody k) (axisBody lam) := by
  by_cases hz : ∀ i ≤ d, a i = 0
  · exact ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ => le_rfl,
      zero_axis_realization hd hz⟩
  · have hne : ∃ i ≤ d, a i ≠ 0 := by simpa only [not_forall, exists_prop] using hz
    obtain ⟨h⟩ := intervalSupport_of_criterion hc hne
    let C := commonScale d (a h.left)
    have hC : 0 < C := commonScale_pos (h.positive _ le_rfl h.left_le_right)
    have hn := boundary_axes_nonnegative h hC.le
    exact ⟨leftAxes d h.left C 0, rightAxes d h.left h.right C a 0,
      hn.1, hn.2, boundary_axis_realization hd h hc⟩

end VolumePolynomials.BinarySimplex

end
end BinaryBoundaryRealization

@[expose] public section BinaryRealizationCriterion

noncomputable section

namespace VolumePolynomials.BinarySimplex

/-- Theorem 2.3 in the binomial normalization of the paper,
with all nonnegative weights and all degenerate zero patterns retained. -/
theorem realization_iff_criterion {d : ℕ} (hd : 0 < d) (a : ℕ → ℝ) :
    (∃ K L : Body d, Realizes d a K L) ↔ BinarySequences.Criterion d a := by
  constructor
  · rintro ⟨K, L, h⟩
    exact BinaryMixed.criterion_of_realizes hd h
  · intro h
    obtain ⟨k, lam, hk, hlam, hreal⟩ := exists_axis_realization hd h
    exact ⟨AxisSimplex.axisBody k, AxisSimplex.axisBody lam, hreal⟩

end VolumePolynomials.BinarySimplex

end
end BinaryRealizationCriterion

@[expose] public section BinarySemialgebraic

noncomputable section

/-! The binary case of Theorem 1 in ordinary monomial coordinates.
Theorem 2.3 gives finitely many inequalities after binomial normalization. -/

open Set MvPolynomial

namespace VolumePolynomials

/-- Polynomial extracting the ith binary coefficient divided by its binomial multiplicity. -/
def binaryCoordinatePolynomial (d : ℕ) (i : Fin (d + 1)) :
    MvPolynomial (MultiIndex 2 d) ℝ :=
  C (1 / (d.choose i.val : ℝ)) * X (binaryIndex d i)

theorem eval_binaryCoordinatePolynomial {d : ℕ} (c : Coefficients 2 d)
    (i : Fin (d + 1)) :
    MvPolynomial.eval c (binaryCoordinatePolynomial d i) = binaryNormalizedSequence c i.val := by
  rw [binaryNormalizedSequence_apply]
  simp only [binaryCoordinatePolynomial, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  ring

/-- Pairs of indices satisfying 1 ≤ i ≤ j < d. -/
abbrev BinaryAdmissiblePair (d : ℕ) :=
  {p : Fin (d + 1) × Fin (d + 1) // 1 ≤ p.1.val ∧ p.1.val ≤ p.2.val ∧ p.2.val < d}

/-- Product of normalized coefficients at the outer positions i−1 and j+1. -/
def binaryLeftPolynomial (d : ℕ) (p : BinaryAdmissiblePair d) :
    MvPolynomial (MultiIndex 2 d) ℝ :=
  binaryCoordinatePolynomial d ⟨p.val.1.val - 1, by have h := p.val.1.isLt; omega⟩ *
    binaryCoordinatePolynomial d ⟨p.val.2.val + 1, by have h := p.property.2.2; omega⟩

/-- Product of normalized coefficients at the two interior positions i and j. -/
def binaryRightPolynomial (d : ℕ) (p : BinaryAdmissiblePair d) :
    MvPolynomial (MultiIndex 2 d) ℝ :=
  binaryCoordinatePolynomial d p.val.1 * binaryCoordinatePolynomial d p.val.2

theorem binaryCriterion_set_eq (d : ℕ) :
    {c : Coefficients 2 d | BinarySequences.Criterion d (binaryNormalizedSequence c)} =
      (⋂ i : Fin (d + 1), {c | 0 ≤ MvPolynomial.eval c (binaryCoordinatePolynomial d i)}) ∩
      (⋂ p : BinaryAdmissiblePair d,
        {c | MvPolynomial.eval c (binaryLeftPolynomial d p) ≤
          MvPolynomial.eval c (binaryRightPolynomial d p)}) := by
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
    eval_binaryCoordinatePolynomial, binaryLeftPolynomial, binaryRightPolynomial,
    MvPolynomial.eval_mul]
  constructor
  · intro h
    refine ⟨fun i => h.1 i.val (Nat.le_of_lt_succ i.isLt), ?_⟩
    intro p
    simpa only [eval_binaryCoordinatePolynomial] using
      h.2 p.val.1.val p.val.2.val p.property.1 p.property.2.1 p.property.2.2
  · rintro ⟨hn, hp⟩
    constructor
    · intro i hid
      exact hn ⟨i, Nat.lt_succ_of_le hid⟩
    · intro i j hi hij hjd
      let p : BinaryAdmissiblePair d :=
        ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hi, hij, hjd⟩
      simpa only [p, eval_binaryCoordinatePolynomial] using hp p

theorem isSemialgebraic_binaryCriterion (d : ℕ) :
    TauCeti.IsSemialgebraic
      {c : Coefficients 2 d | BinarySequences.Criterion d (binaryNormalizedSequence c)} := by
  rw [binaryCriterion_set_eq]
  apply TauCeti.IsSemialgebraic.inter
  · exact TauCeti.IsSemialgebraic.iInter (fun i =>
      TauCeti.isSemialgebraic_eval_nonneg (binaryCoordinatePolynomial d i))
  · exact TauCeti.IsSemialgebraic.iInter (fun p =>
      TauCeti.isSemialgebraic_eval_le (binaryLeftPolynomial d p) (binaryRightPolynomial d p))

theorem twoBody_realizable_iff {d : ℕ} (hd : 0 < d) (c : Coefficients 2 d) :
    c ∈ VolumeLocus 2 d ↔ BinarySequences.Criterion d (binaryNormalizedSequence c) := by
  rw [binary_volumeLocus_iff, BinarySimplex.realization_iff_criterion hd]

theorem isSemialgebraic_twoBody {d : ℕ} (hd : 0 < d) :
    TauCeti.IsSemialgebraic (VolumeLocus 2 d) := by
  have heq : VolumeLocus 2 d =
      {c | BinarySequences.Criterion d (binaryNormalizedSequence c)} := by
    ext c
    exact twoBody_realizable_iff hd c
  rw [heq]
  exact isSemialgebraic_binaryCriterion d

theorem isSemialgebraic_oneBody {d : ℕ} (hd : 0 < d) :
    TauCeti.IsSemialgebraic (VolumeLocus 1 d) := by
  have heq : VolumeLocus 1 d = {c | 0 ≤ c (oneIndex d)} := by
    ext c
    exact oneBody_realizable_iff hd c
  rw [heq]
  simpa only [MvPolynomial.eval_X] using
    TauCeti.isSemialgebraic_eval_nonneg (MvPolynomial.X (oneIndex d) : MvPolynomial
      (MultiIndex 1 d) ℝ)

theorem isSemialgebraic_volumeLocus_of_le_two {n d : ℕ}
    (hn : 1 ≤ n) (hd : 0 < d) (hn2 : n ≤ 2) :
    TauCeti.IsSemialgebraic (VolumeLocus n d) := by
  have h : n = 1 ∨ n = 2 := by omega
  rcases h with rfl | rfl
  · exact isSemialgebraic_oneBody hd
  · exact isSemialgebraic_twoBody hd

end VolumePolynomials

end
end BinarySemialgebraic

end Papers.HeineShephard
