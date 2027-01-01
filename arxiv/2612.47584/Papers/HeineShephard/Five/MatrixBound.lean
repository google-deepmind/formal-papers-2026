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

public import Mathlib.Analysis.Convex.KreinMilman
public import Papers.HeineShephard.Approximation.Metric

/-!
# The matrix construction in §5.4

The finite cover consists of boxes cut by the sum-one hyperplane. Each
extreme point has at most one coordinate strictly between its two bounds.
The matrix polytope uses *pairs* of vertices belonging to the same piece.

The trace estimate is written as an affine functional of the matrix. At
`v wᵀ` it takes the value `⟨v-c,w-c⟩`, and at `c cᵀ` it vanishes. Thus at
least one generating pair has a nonpositive inner product after centering.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Comparison

open Set Finset Approximation

variable {ι : Type} [Fintype ι]

/-- A box sliced by the hyperplane of total mass one. -/
def slice (l u : ι → ℝ) : Set (ι → ℝ) :=
  {x | ∑ i, x i = 1} ∩ Icc l u

private theorem convex_slice (l u : ι → ℝ) : Convex ℝ (slice l u) := by
  refine Convex.inter ?_ (convex_Icc l u)
  intro x hx y hy a b _ _ hab
  change (∑ i, x i) = 1 at hx
  change (∑ i, y i) = 1 at hy
  change (∑ i, (a * x i + b * y i)) = 1
  rwa [sum_add_distrib, ← mul_sum, ← mul_sum, hx, hy, mul_one, mul_one]

private theorem at_bound {l u x : ι → ℝ} (hx : x ∈ (slice l u).extremePoints ℝ)
    {i j : ι} (hij : i ≠ j) (hi : x i ≠ l i) (hi' : x i ≠ u i) :
    x j = l j ∨ x j = u j := by
  classical
  by_contra! h
  obtain ⟨⟨hs, hl, hu⟩, he⟩ := (convex_slice l u).mem_extremePoints_iff_forall_add_sub.mp hx
  let r := min (min (x i - l i) (u i - x i)) (min (x j - l j) (u j - x j))
  have hr : 0 < r := lt_min (lt_min (sub_pos.mpr ((hl i).lt_of_ne hi.symm))
    (sub_pos.mpr ((hu i).lt_of_ne hi'))) (lt_min (sub_pos.mpr ((hl j).lt_of_ne h.1.symm))
      (sub_pos.mpr ((hu j).lt_of_ne h.2)))
  have hb : (r ≤ x i - l i ∧ r ≤ u i - x i) ∧ r ≤ x j - l j ∧ r ≤ u j - x j := by
    rw [← le_min_iff, ← le_min_iff, ← le_min_iff]
  let y : ι → ℝ := fun a => (if a = i then r else 0) - (if a = j then r else 0)
  have hy : ∑ a, y a = 0 := by simp [y, sum_sub_distrib]
  have hv (a : ι) : x a + y a ∈ Icc (l a) (u a) ∧ x a - y a ∈ Icc (l a) (u a) := by
    by_cases hai : a = i
    · subst a
      simp only [y, ite_eq_left, ite_eq_right hij, sub_zero, Set.mem_Icc]
      exact ⟨⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩,
        ⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩⟩
    by_cases haj : a = j
    · subst a
      simp only [y, ite_eq_left, ite_eq_right hai, Set.mem_Icc]
      exact ⟨⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩,
        ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩⟩
    simp [y, hai, haj, hl a, hu a]
  have hzero := he y
    ⟨by simp only [Set.mem_ofPred_eq, Pi.add_apply, sum_add_distrib, hy, add_zero]; exact hs,
      fun a => (hv a).1.1, fun a => (hv a).1.2⟩
    ⟨by simp only [Set.mem_ofPred_eq, Pi.sub_apply, sum_sub_distrib, hy, sub_zero]; exact hs,
      fun a => (hv a).2.1, fun a => (hv a).2.2⟩
  exact hr.ne' (by simpa [y, hij] using congrFun hzero i)

/-- Fix every coordinate except the pivot at an endpoint, then use the
sum equation to determine the pivot. -/
def candidate {R : Type} [AddCommGroup R] [One R] (l u : ι → R)
    (p : ι × (ι → Bool)) (i : ι) : R := by
  classical
  let b (a : ι) := if p.2 a then u a else l a
  exact if i = p.1 then 1 - ∑ j ∈ univ.erase p.1, b j else b i

theorem candidate_of_extreme [Nonempty ι] {l u x : ι → ℝ}
    (hx : x ∈ (slice l u).extremePoints ℝ) : x ∈ Set.range (candidate l u) := by
  classical
  have ha : ∃ i : ι, ∀ j, j ≠ i → x j = l j ∨ x j = u j := by
    by_cases h : ∀ j, x j = l j ∨ x j = u j
    · exact ⟨Classical.arbitrary ι, fun j _ => h j⟩
    push Not at h
    obtain ⟨i, hi, hi'⟩ := h
    exact ⟨i, fun _ hj => at_bound hx hj.symm hi hi'⟩
  obtain ⟨i, hi⟩ := ha
  let p (j : ι) := decide (x j = u j)
  have hp (j : ι) (hj : j ≠ i) : (if p j then u j else l j) = x j := by
    simp only [p, decide_eq_true_eq]
    split
    · exact Eq.symm ‹_›
    · exact ((hi j hj).resolve_right ‹_›).symm
  refine ⟨(i, p), ?_⟩
  funext j
  by_cases hj : j = i
  · subst j
    simp only [candidate, ite_eq_left]
    have hs : ∑ a, x a = 1 := (extremePoints_subset hx).1
    rw [← hs, ← add_sum_erase univ x (mem_univ i), sum_congr (s₁ := univ.erase i)
      (s₂ := univ.erase i) rfl (fun a ha => hp a (mem_erase.mp ha).1)]
    ring
  simpa only [candidate, ite_eq_right hj] using hp j hj

theorem extreme_of_candidate {l u : ι → ℝ} (p : ι × (ι → Bool))
    (h : candidate l u p ∈ slice l u) :
    candidate l u p ∈ (slice l u).extremePoints ℝ := by
  classical
  apply (convex_slice l u).mem_extremePoints_iff_forall_add_sub.mpr
  refine ⟨h, ?_⟩
  rintro y ⟨hs, hl, hu⟩ ⟨_, hl', hu'⟩
  have he (i : ι) (hi : i ≠ p.1) : y i = 0 := by
    have hl₁ := hl i
    have hl₂ := hl' i
    have hu₁ := hu i
    have hu₂ := hu' i
    simp only [Pi.add_apply, Pi.sub_apply, candidate, ite_eq_right hi] at hl₁ hl₂ hu₁ hu₂
    cases hp : p.2 i <;> simp [hp] at hl₁ hl₂ hu₁ hu₂ <;> linarith
  have hsum : ∑ i, y i = 0 := by
    change (∑ i, (candidate l u p + y) i) = 1 at hs
    simp only [Pi.add_apply, sum_add_distrib, show ∑ i, candidate l u p i = 1 from h.1] at hs
    linarith
  ext i
  by_cases hi : i = p.1
  · rw [sum_eq_single p.1 (fun j _ hj => he j hj) (by simp)] at hsum
    exact hi.symm ▸ hsum
  exact he i hi

theorem finite_slice_vertices [Nonempty ι] (l u : ι → ℝ) :
    ((slice l u).extremePoints ℝ).Finite :=
  (Set.finite_range (candidate l u)).subset fun _ h => candidate_of_extreme h

theorem slice_hull [Nonempty ι] (l u : ι → ℝ) :
    convexHull ℝ ((slice l u).extremePoints ℝ) = slice l u := by
  have hc : IsCompact (slice l u) :=
    isCompact_Icc.inter_left (isClosed_eq (by fun_prop) continuous_const)
  have he := closure_convexHull_extremePoints hc (convex_slice l u)
  rwa [((finite_slice_vertices l u).isClosed_convexHull ℝ).closure_eq] at he

/-- Each cell has side `1/(ms)`. The last cell permits coordinates equal to one. -/
abbrev Cell (ι : Type) [Fintype ι] (s : ℕ) := ι → Fin (Fintype.card ι * s + 1)

/-- Lower corner of a grid cell before clipping by the majorant. -/
def lower (s : ℕ) (j : Cell ι s) (i : ι) : ℝ :=
  (j i).val / ((Fintype.card ι : ℝ) * s)

/-- Upper corner clipped coordinatewise by the majorant. -/
def upper (s : ℕ) (g : ι → ℝ) (j : Cell ι s) (i : ι) : ℝ :=
  min (g i) (((j i).val + 1 : ℝ) / ((Fintype.card ι : ℝ) * s))

/-- The vertex sets of the individual pieces before taking a matrix hull. -/
def pieces (G : Set (ι → ℝ)) (s : ℕ) : Set (Set (ι → ℝ)) :=
  ⋃ g ∈ G, Set.range fun j : Cell ι s => (slice (lower s j) (upper s g j)).extremePoints ℝ

theorem pieces_finite {G : Set (ι → ℝ)} (hG : G.Finite) (s : ℕ) : (pieces G s).Finite :=
  hG.biUnion fun _ _ => Set.finite_range _

variable [Nonempty ι] {s : ℕ} {G : Set (ι → ℝ)} {S : Set (ι → ℝ)}

theorem piece_finite (h : S ∈ pieces G s) : S.Finite := by
  obtain ⟨g, _, j, rfl⟩ := Set.mem_iUnion₂.mp h
  exact finite_slice_vertices _ _

omit [Nonempty ι] in
theorem piece_data (h : S ∈ pieces G s) {x : ι → ℝ} (hx : x ∈ S) :
    (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∃ g ∈ G, ∀ i, x i ≤ g i := by
  obtain ⟨g, hg, j, rfl⟩ := Set.mem_iUnion₂.mp h
  obtain ⟨hs, hl, hu⟩ := extremePoints_subset hx
  exact ⟨fun i => (show 0 ≤ lower s j i by unfold lower; positivity).trans (hl i), hs,
    g, hg, fun i => (hu i).trans (min_le_left _ _)⟩

omit [Nonempty ι] in
theorem piece_width (h : S ∈ pieces G s) {x y : ι → ℝ} (hx : x ∈ S) (hy : y ∈ S) (i : ι) :
    |x i - y i| ≤ 1 / ((Fintype.card ι : ℝ) * s) := by
  obtain ⟨g, _, j, rfl⟩ := Set.mem_iUnion₂.mp h
  have hxy {x y : ι → ℝ} (hx : x ∈ (slice (lower s j) (upper s g j)).extremePoints ℝ)
      (hy : y ∈ (slice (lower s j) (upper s g j)).extremePoints ℝ) :
      x i - y i ≤ 1 / ((Fintype.card ι : ℝ) * s) := by
    have hu := ((extremePoints_subset hx).2.2 i).trans (min_le_right _ _)
    have hl := (extremePoints_subset hy).2.1 i
    unfold lower at hl
    rw [add_div] at hu
    linarith
  exact abs_sub_le_iff.mpr ⟨hxy hx hy, hxy hy hx⟩

/-- The subring of rational real scalars used for the finite certificates. -/
def rationalScalars : Subring ℝ := (algebraMap ℚ ℝ).range

/-- All vertices are rational when the majorants are rational. -/
theorem piece_rational (hG : ∀ g ∈ G, ∀ i, g i ∈ rationalScalars)
    (h : S ∈ pieces G s) {x : ι → ℝ} (hx : x ∈ S) (i : ι) :
    x i ∈ rationalScalars := by
  classical
  obtain ⟨g, hg, j, rfl⟩ := Set.mem_iUnion₂.mp h
  obtain ⟨p, rfl⟩ := candidate_of_extreme hx
  let b (a : ι) := if p.2 a then upper s g j a else lower s j a
  have hb (a : ι) : b a ∈ rationalScalars := by
    unfold b
    split
    · rw [upper, min_def]
      split
      · exact hG g hg a
      exact ⟨((j a).val + 1 : ℚ) / (Fintype.card ι * (s : ℚ)), by simp⟩
    exact ⟨((j a).val : ℚ) / (Fintype.card ι * (s : ℚ)), by simp [lower]⟩
  change (if i = p.1 then 1 - ∑ a ∈ univ.erase p.1, b a else b i) ∈ rationalScalars
  split
  · exact rationalScalars.sub_mem rationalScalars.one_mem
      (rationalScalars.sum_mem fun a _ => hb a)
  exact hb i

theorem piece_cover (hs : 0 < s) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (hc' : ∑ i, c i = 1)
    (hg : ∃ g ∈ G, ∀ i, c i ≤ g i) : ∃ S ∈ pieces G s, c ∈ convexHull ℝ S := by
  obtain ⟨g, hg, hcg⟩ := hg
  let M := (Fintype.card ι : ℝ) * s
  have hp : 0 < M := by unfold M; positivity
  have hu (i : ι) : ⌊c i * M⌋₊ < Fintype.card ι * s + 1 := by
    have h₁ : c i ≤ 1 := (single_le_sum (fun j _ => hc j) (mem_univ i)).trans_eq hc'
    apply Nat.lt_succ_of_le
    have hm : c i * M ≤ ((Fintype.card ι * s : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact mul_le_of_le_one_left hp.le h₁
    exact Nat.floor_le_of_le hm
  let j : Cell ι s := fun i => ⟨_, hu i⟩
  refine ⟨_, Set.mem_iUnion₂.mpr ⟨g, hg, j, rfl⟩, ?_⟩
  rw [slice_hull]
  exact ⟨hc', fun i => (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg (hc i) hp.le)),
    fun i => le_min (hcg i) ((le_div_iff₀ hp).mpr (Nat.lt_floor_add_one _).le)⟩

/-- The ordered outer product, with no symmetry assumption on the factors. -/
def outer (v w : ι → ℝ) (i j : ι) : ℝ := v i * w j

/-- The matrix polytope `Dₛ` in (5.7). -/
def matrixHull (P : Set (Set (ι → ℝ))) : Set (ι → ι → ℝ) :=
  convexHull ℝ {M | ∃ S ∈ P, ∃ v ∈ S, ∃ w ∈ S, M = outer v w}

omit [Fintype ι] [Nonempty ι] in
theorem outer_in_hull {P : Set (Set (ι → ℝ))} (h : S ∈ P) {x y : ι → ℝ}
    (hx : x ∈ convexHull ℝ S) (hy : y ∈ convexHull ℝ S) : outer x y ∈ matrixHull P := by
  let D := matrixHull P
  have hc : Convex ℝ D := convex_convexHull _ _
  let f (z : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ι → ℝ) :=
    { toFun := fun w => outer z w
      map_add' := by intros; ext; simp [outer, mul_add]
      map_smul' := by intros; ext; simp [outer]; ring }
  let g : (ι → ℝ) →ₗ[ℝ] (ι → ι → ℝ) :=
    { toFun := fun z => outer z y
      map_add' := by intros; ext; simp [outer, add_mul]
      map_smul' := by intros; ext; simp [outer, mul_assoc] }
  refine convexHull_min (t := g ⁻¹' D) ?_ (hc.linear_preimage g) hx
  intro z hz
  refine convexHull_min (t := f z ⁻¹' D) ?_ (hc.linear_preimage (f z)) hy
  intro w hw
  exact subset_convexHull ℝ _ ⟨S, h, z, hz, w, hw, rfl⟩

private def centeredTrace (c : ι → ℝ) : (ι → ι → ℝ) →ₗ[ℝ] ℝ where
  toFun M := ∑ i, (M i i - c i * ∑ j, (M i j + M j i))
  map_add' M N := by
    simp only [Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have he : ∑ j, (M i j + N i j + (M j i + N j i)) =
        ∑ j, (M i j + M j i + (N i j + N j i)) :=
      sum_congr rfl fun _ _ => by ring
    rw [he, sum_add_distrib]
    ring
  map_smul' a M := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [← mul_add, ← mul_sum]
    ring

omit [Nonempty ι] in
private theorem centeredTrace_outer {v w : ι → ℝ} (c : ι → ℝ)
    (hv : ∑ i, v i = 1) (hw : ∑ i, w i = 1) :
    centeredTrace c (outer v w) + ∑ i, c i ^ 2 = ∑ i, (v i - c i) * (w i - c i) := by
  change (∑ i, (v i * w i - c i * ∑ j, (v i * w j + v j * w i))) + _ = _
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, hv, hw]
  ring

omit [Nonempty ι] in
private theorem pair_close {c v w : ι → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : (∑ i, (v i - c i) * (w i - c i)) ≤ 0) (hw : ∀ i, |v i - w i| ≤ r) :
    gap c v ≤ Fintype.card ι * r := by
  have hs : (∑ i, (v i - c i) ^ 2) ≤ (Fintype.card ι : ℝ) * r ^ 2 := by
    have he : (∑ i, (v i - c i) ^ 2) + (∑ i, (w i - c i) ^ 2) -
        2 * (∑ i, (v i - c i) * (w i - c i)) = ∑ i, (v i - w i) ^ 2 := by
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    have hb : (∑ i, (v i - w i) ^ 2) ≤ ∑ _ : ι, r ^ 2 :=
      sum_le_sum fun i _ => by simpa using pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
    rw [sum_const, card_univ, nsmul_eq_mul] at hb
    linarith [show 0 ≤ ∑ i, (w i - c i) ^ 2 from sum_nonneg fun _ _ => sq_nonneg _]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1 : ℝ)) (fun i => |v i - c i|)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs] at hc
  rw [gap_comm, gap]
  have hh := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)
  exact le_of_sq_le_sq (by nlinarith) (by positivity)

/-- The row sums, column sums and trace force a vertex of one piece to be
within ℓ¹ distance `1/s` of the rank-one point. -/
theorem close_vertex {c : ι → ℝ} (hc : ∑ i, c i = 1)
    (h : outer c c ∈ matrixHull (pieces G s)) :
    ∃ S ∈ pieces G s, ∃ v ∈ S, gap c v ≤ 1 / (s : ℝ) := by
  by_contra! hn
  let T := centeredTrace c
  let B := -∑ i, c i ^ 2
  have hb : outer c c ∈ T ⁻¹' Ioi B := by
    refine convexHull_min ?_ ((convex_Ioi B).linear_preimage T) h
    rintro _ ⟨S, hS, v, hv, w, hw, rfl⟩
    apply lt_of_not_ge
    intro ht
    have hv' := (piece_data hS hv).2.1
    have hw' := (piece_data hS hw).2.1
    have hi : (∑ i, (v i - c i) * (w i - c i)) ≤ 0 := by
      rw [← centeredTrace_outer c hv' hw']
      change centeredTrace c (outer v w) ≤ -(∑ i, c i ^ 2) at ht
      linarith
    have he := pair_close (by positivity) hi (piece_width hS hv hw)
    have hp : (Fintype.card ι : ℝ) ≠ 0 := by positivity
    rw [show (Fintype.card ι : ℝ) * (1 / ((Fintype.card ι : ℝ) * s)) =
      1 / (s : ℝ) by rw [← div_div, ← mul_div_assoc, mul_div_cancel₀ _ hp]] at he
    exact (hn S hS v hv).not_ge he
  change -(∑ i, c i ^ 2) < centeredTrace c (outer c c) at hb
  have he := centeredTrace_outer c hc hc
  simp only [sub_self, mul_zero, sum_const_zero] at he
  linarith

open VolumePolynomials

/-- The two inclusions in (5.7) for any finite list of box majorants
satisfying the outer approximation bound. -/
theorem matrix_bounds {n d s : ℕ} [Nonempty (MultiIndex n d)] (hs : 0 < s)
    (G : Set (Coefficients n d))
    (hG : ∀ c : Coefficients n d, CoeffSpace.InSimplex c → (∃ g ∈ G, ∀ i, c i ≤ g i) →
      Near c (16 * (d : ℝ) ^ 3 / s)) (c : Coefficients n d) (hc : CoeffSpace.InSimplex c) :
    ((∃ g ∈ G, ∀ i, c i ≤ g i) → outer c c ∈ matrixHull (pieces G s)) ∧
    (outer c c ∈ matrixHull (pieces G s) → Near c ((16 * (d : ℝ) ^ 3 + 1) / s)) := by
  constructor
  · intro h
    obtain ⟨S, hS, hx⟩ := piece_cover hs hc.1 hc.2 h
    exact outer_in_hull hS hx hx
  · intro h
    obtain ⟨S, hS, v, hv, he⟩ := close_vertex hc.2 h
    obtain ⟨hv₁, hv₂, hw⟩ := piece_data hS hv
    obtain ⟨x, hx, hh⟩ := hG v ⟨hv₁, hv₂⟩ hw
    refine ⟨x, hx, (gap_triangle c v x).trans ?_⟩
    rw [add_div]
    linarith

end Papers.HeineShephard.Comparison
end
