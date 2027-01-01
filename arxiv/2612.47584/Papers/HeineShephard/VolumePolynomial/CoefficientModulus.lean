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

public import Papers.HeineShephard.VolumePolynomial.BodyNormalization
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.RationalInterpolation
public import Papers.HeineShephard.VolumePolynomial.VolumePolynomialExistence

namespace Papers.HeineShephard

@[expose] public section RationalHullSampling

/-!
# Executable samples for rational vertex lists

All lists used in the algorithm have explicit order. In particular no
noncomputable conversion from a finset to a list is used. Actual finite
Minkowski sums are represented by all finite choices of one listed vertex
from each summand; their volume samples are computed with the certified
box-counting search.
-/

open Set Finset MeasureTheory
open scoped Pointwise BigOperators

namespace VolumePolynomials.RationalHulls

/-- Point in d-dimensional rational coordinate space. -/
abbrev RationalPoint (d : ℕ) := Fin d → ℚ

/-- Cast the rational coordinates of a point to real numbers. -/
def realPoint {d : ℕ} (x : RationalPoint d) : Space d := fun i => (x i : ℝ)

theorem realPoint_zero (d : ℕ) : realPoint (0 : RationalPoint d) = (0 : Space d) := by
  funext i
  change ((0 : ℚ) : ℝ) = 0
  exact Rat.cast_zero

/-- Real point set underlying the finite list of rational vertices. -/
def vertices {d : ℕ} (L : List (RationalPoint d)) : Set (Space d) :=
  realPoint '' {x | x ∈ L}

/-- Real convex hull of the listed rational vertices. -/
def hull {d : ℕ} (L : List (RationalPoint d)) : Set (Space d) := convexHull ℝ (vertices L)

theorem vertices_finite {d : ℕ} (L : List (RationalPoint d)) : (vertices L).Finite := by
  simpa only [vertices, List.coe_toFinset] using L.toFinset.finite_toSet.image realPoint

theorem vertices_eq_range {d : ℕ} (L : List (RationalPoint d)) :
    vertices L = range (fun i : Fin L.length => realPoint (L.get i)) := by
  ext x
  simp only [vertices, Set.mem_image, Set.mem_ofPred_eq, List.mem_iff_get, Set.mem_range]
  constructor
  · rintro ⟨v, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨L.get i, ⟨i, rfl⟩, rfl⟩

/-- Convex body associated to the hull of a nonempty rational vertex list. -/
noncomputable def body {d : ℕ} (L : List (RationalPoint d)) (hL : 0 ∈ L) : Body d where
  carrier := hull L
  convex' := convex_convexHull ℝ _
  isCompact' := (vertices_finite L).isCompact_convexHull ℝ
  nonempty' := ⟨(0 : Space d),
    subset_convexHull ℝ _ ⟨(0 : RationalPoint d), hL, realPoint_zero d⟩⟩

theorem zero_mem_body {d : ℕ} (L : List (RationalPoint d)) (hL : 0 ∈ L) :
    (0 : Space d) ∈ body L hL :=
  subset_convexHull ℝ _ ⟨(0 : RationalPoint d), hL, realPoint_zero d⟩

theorem body_subset_box {d : ℕ} (L : List (RationalPoint d)) (hL : 0 ∈ L)
    (R : ℚ) (hbox : ∀ v ∈ L, ∀ i, |v i| ≤ R) :
    (body L hL : Set (Space d)) ⊆ Icc (fun _ => -(R : ℝ)) (fun _ => (R : ℝ)) := by
  apply convexHull_min _ (convex_Icc _ _)
  rintro x ⟨v, hv, rfl⟩
  constructor
  · intro i
    have h := (abs_le.mp (hbox v hv i)).1
    change -(R : ℝ) ≤ (v i : ℝ)
    exact_mod_cast h
  · intro i
    have h := (abs_le.mp (hbox v hv i)).2
    change (v i : ℝ) ≤ (R : ℝ)
    exact_mod_cast h

/-- Sum of the absolute coordinates of all vertices bounding the radius of the hull. -/
def radiusBound {d : ℕ} (L : List (RationalPoint d)) : ℚ :=
  (L.map (fun v => ∑ i, |v i|)).sum

/-- Natural ceiling of the rational vertex radius bound. -/
def integerRadius {d : ℕ} (L : List (RationalPoint d)) : ℕ := ⌈radiusBound L⌉₊

theorem abs_le_radiusBound {d : ℕ} (L : List (RationalPoint d))
    {v : RationalPoint d} (hv : v ∈ L) (i : Fin d) : |v i| ≤ radiusBound L := by
  apply (Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)).trans
  exact List.single_le_sum (by
    intro q hq
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
    exact Finset.sum_nonneg (fun j _ => abs_nonneg (w j))) _ (List.mem_map.mpr ⟨v, hv, rfl⟩)

theorem hull_subset_ambient {d : ℕ} (L : List (RationalPoint d)) :
    hull L ⊆ RationalElimination.ambientBox d (integerRadius L) := by
  have hclosed : hull L ⊆ Icc (fun _ : Fin d => -(integerRadius L : ℝ))
      (fun _ => (integerRadius L : ℝ)) := by
    apply convexHull_min _ (convex_Icc _ _)
    rintro x ⟨v, hv, rfl⟩
    have hcoord (i : Fin d) : |realPoint v i| ≤ (integerRadius L : ℝ) := by
      have h := (abs_le_radiusBound L hv i).trans (Nat.le_ceil (radiusBound L))
      change |(v i : ℝ)| ≤ (integerRadius L : ℝ)
      rw [← Rat.cast_abs]
      exact_mod_cast h
    exact ⟨fun i => (abs_le.mp (hcoord i)).1, fun i => (abs_le.mp (hcoord i)).2⟩
  intro x hx i
  have h := hclosed hx
  exact ⟨by change -((integerRadius L : ℝ) + 1) < x i; linarith [h.1 i],
    by change x i ≤ (integerRadius L : ℝ) + 1; linarith [h.2 i]⟩

theorem halfspaces_solution_eq_hull {d : ℕ} (L : List (RationalPoint d)) :
    RationalElimination.solutionSet (RationalElimination.hullHalfspaces L.get) = hull L := by
  ext x
  rw [RationalElimination.solutionSet, Set.mem_ofPred_eq,
    RationalElimination.hullHalfspaces_correct, hull, vertices_eq_range]
  rfl

/-- The radius and every halfspace are computed from the given finite list. -/
def approximateHullVolume {d : ℕ} (L : List (RationalPoint d)) (ε : ℚ) (hε : 0 < ε) : ℚ :=
  RationalElimination.approximateVolume (RationalElimination.hullHalfspaces L.get)
    (integerRadius L) (by rw [halfspaces_solution_eq_hull]; exact hull_subset_ambient L) ε hε

theorem approximateHullVolume_correct {d : ℕ} (L : List (RationalPoint d))
    (ε : ℚ) (hε : 0 < ε) :
    |(approximateHullVolume L ε hε : ℝ) - volume.real (hull L)| < (ε : ℝ) := by
  unfold approximateHullVolume
  simpa only [halfspaces_solution_eq_hull] using
    RationalElimination.approximateVolume_correct
      (RationalElimination.hullHalfspaces L.get) (integerRadius L)
      (by rw [halfspaces_solution_eq_hull]; exact hull_subset_ambient L) ε hε

/-- Ordered finite Cartesian products. -/
def selections {α : Type*} : {n : ℕ} → (Fin n → List α) → List (Fin n → α)
  | 0, _ => [Fin.elim0]
  | _n + 1, L => (L 0).flatMap (fun a => (selections (Fin.tail L)).map (Fin.cons a))

theorem mem_selections {α : Type*} {n : ℕ} (L : Fin n → List α) (f : Fin n → α) :
    f ∈ selections L ↔ ∀ i, f i ∈ L i := by
  induction n with
  | zero =>
      simp only [selections, List.mem_singleton]
      constructor
      · intro _ i
        exact Fin.elim0 i
      · intro _
        funext i
        exact Fin.elim0 i
  | succ n ih =>
      simp only [selections, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨a, ha, g, hg, rfl⟩ i
        cases i using Fin.cases with
        | zero => exact ha
        | succ i => exact (ih (Fin.tail L) g).mp hg i
      · intro h
        exact ⟨f 0, h 0, Fin.tail f, (ih (Fin.tail L) (Fin.tail f)).mpr (fun i => h i.succ),
          Fin.cons_self_tail f⟩

/-- List of weighted sums obtained by selecting one vertex of each hull. -/
def weightedVertices {n d : ℕ} (L : Fin n → List (RationalPoint d))
    (t : Fin n → ℚ) : List (RationalPoint d) :=
  (selections L).map (fun f => ∑ i, t i • f i)

theorem mem_weightedVertices {n d : ℕ} (L : Fin n → List (RationalPoint d))
    (t : Fin n → ℚ) (v : RationalPoint d) :
    v ∈ weightedVertices L t ↔ ∃ f : Fin n → RationalPoint d,
      (∀ i, f i ∈ L i) ∧ ∑ i, t i • f i = v := by
  simp only [weightedVertices, List.mem_map, mem_selections]

theorem zero_mem_weightedVertices {n d : ℕ} (L : Fin n → List (RationalPoint d))
    (hL : ∀ i, 0 ∈ L i) (t : Fin n → ℚ) : 0 ∈ weightedVertices L t := by
  exact Iff.mpr (mem_weightedVertices L t 0) ⟨fun _ => 0, hL, by simp⟩

theorem vertices_weightedVertices {n d : ℕ} (L : Fin n → List (RationalPoint d))
    (t : Fin n → ℚ) :
    vertices (weightedVertices L t) = ∑ i, (t i : ℝ) • vertices (L i) := by
  classical
  ext x
  rw [Set.mem_fintype_sum]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨f, hf, rfl⟩ := Iff.mp (mem_weightedVertices L t v) hv
    refine ⟨fun i => (t i : ℝ) • realPoint (f i), ?_, ?_⟩
    · intro i
      exact ⟨realPoint (f i), ⟨f i, hf i, rfl⟩, rfl⟩
    · ext j
      simp [realPoint]
  · rintro ⟨a, ha, rfl⟩
    have hpoints : ∀ i, ∃ q ∈ L i, (t i : ℝ) • realPoint q = a i := by
      intro i
      obtain ⟨y, ⟨q, hq, rfl⟩, hqy⟩ := ha i
      exact ⟨q, hq, hqy⟩
    choose q hq hqa using hpoints
    refine ⟨∑ i, t i • q i, Iff.mpr (mem_weightedVertices L t _) ⟨q, hq, rfl⟩, ?_⟩
    rw [show (∑ i, a i) = ∑ i, (t i : ℝ) • realPoint (q i) by simp only [hqa]]
    ext j
    simp [realPoint]

theorem hull_weightedVertices {n d : ℕ} (L : Fin n → List (RationalPoint d))
    (t : Fin n → ℚ) :
    hull (weightedVertices L t) = ∑ i, (t i : ℝ) • hull (L i) := by
  rw [hull, vertices_weightedVertices, convexHull_sum]
  simp only [convexHull_smul, hull]

theorem weightedSum_body {n d : ℕ} (L : Fin n → List (RationalPoint d))
    (hL : ∀ i, 0 ∈ L i) (t : Fin n → ℚ) :
    (weightedSum (fun i => body (L i) (hL i)) (fun i => (t i : ℝ)) : Set (Space d)) =
      hull (weightedVertices L t) := by
  rw [weightedSum, coe_sum_body, hull_weightedVertices]
  rfl

/-- Pure rational approximate coefficient vector recovered from all prescribed
positive rational samples. -/
def approximateCoefficients {n d : ℕ} (L : Fin n → List (RationalPoint d))
    (ε : ℚ) (hε : 0 < ε) : MultiIndex n d → ℚ :=
  fun α => ∑ j : Fin (interpolationSize n d), coefficientExtractionWeight α j *
    approximateHullVolume (weightedVertices L (interpolationWeight j)) ε hε

theorem approximateCoefficients_correct {n d : ℕ} (L : Fin n → List (RationalPoint d))
    (hL : ∀ i, 0 ∈ L i) {c : Coefficients n d}
    (hc : Realizes (fun i => body (L i) (hL i)) c) (ε : ℚ) (hε : 0 < ε)
    (α : MultiIndex n d) :
    |(approximateCoefficients L ε hε α : ℝ) - c α| ≤
      (coefficientExtractionBound n d : ℝ) * (ε : ℝ) := by
  rw [coefficient_eq_rational_samples c α]
  simp only [approximateCoefficients, Rat.cast_sum, Rat.cast_mul, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j : Fin (interpolationSize n d),
        |(coefficientExtractionWeight α j : ℝ)| * (ε : ℝ) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub, abs_mul, hc _ (fun i => by exact_mod_cast (interpolationWeight_pos j i).le)]
      change |(coefficientExtractionWeight α j : ℝ)| *
        |(approximateHullVolume _ ε hε : ℝ) - volume.real
          (weightedSum (fun i => body (L i) (hL i))
            (fun i => (interpolationWeight j i : ℝ)) : Set (Space d))| ≤ _
      rw [weightedSum_body]
      exact mul_le_mul_of_nonneg_left (approximateHullVolume_correct _ ε hε).le (abs_nonneg _)
    _ = (∑ j : Fin (interpolationSize n d), |(coefficientExtractionWeight α j : ℝ)|) * (ε : ℝ) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ (coefficientExtractionBound n d : ℝ) * (ε : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (by exact_mod_cast hε.le)
      simp only [coefficientExtractionBound, Rat.cast_sum, Rat.cast_abs]
      exact Finset.single_le_sum
        (fun β _ => Finset.sum_nonneg (fun j _ => abs_nonneg (coefficientExtractionWeight β j : ℝ)))
        (Finset.mem_univ α)

end VolumePolynomials.RationalHulls

end RationalHullSampling

@[expose] public section RationalGridBodies

/-!
# Finite rational grids for every bounded convex body

The enumerable objects are ordered sublists of a finite rational grid,
containing the origin. Every compact convex body in the prescribed box and
containing the origin has a listed convex hull at Hausdorff distance at most
`1/(k+1)`. The approximation theorem covers all dimensions and degenerate bodies.
-/

open Set Metric
open scoped BigOperators Pointwise

namespace VolumePolynomials.RationalHulls

/-- Equally spaced rational grid of step 1/(k+1) on [−R,R]. -/
def coordinateGrid (R k : ℕ) : List ℚ :=
  List.ofFn (fun i : Fin (2 * R * (k + 1) + 1) =>
    ((i.val : ℚ) - (R : ℚ) * (k + 1)) / (k + 1))

theorem zero_mem_coordinateGrid (R k : ℕ) : (0 : ℚ) ∈ coordinateGrid R k := by
  apply List.mem_ofFn.mpr
  refine ⟨⟨R * (k + 1),
    Nat.lt_succ_of_le (Nat.mul_le_mul_right (k + 1) (by omega))⟩, ?_⟩
  simp

theorem abs_le_of_mem_coordinateGrid {R k : ℕ} {q : ℚ}
    (hq : q ∈ coordinateGrid R k) : |q| ≤ (R : ℚ) := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
  have hk : 0 < (k : ℚ) + 1 := by positivity
  have hi : (i.val : ℚ) ≤ 2 * (R : ℚ) * ((k : ℚ) + 1) := by
    exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  have hi0 : 0 ≤ (i.val : ℚ) := by positivity
  rw [abs_le]
  constructor
  · apply (le_div_iff₀ hk).mpr
    nlinarith
  · apply (div_le_iff₀ hk).mpr
    nlinarith

theorem exists_coordinateGrid_near {R k : ℕ} {x : ℝ}
    (hx : -(R : ℝ) ≤ x ∧ x ≤ (R : ℝ)) :
    ∃ q ∈ coordinateGrid R k, |x - (q : ℝ)| ≤ 1 / ((k : ℝ) + 1) := by
  let a : ℝ := ((k : ℝ) + 1) * (x + (R : ℝ))
  have ha : 0 ≤ a := mul_nonneg (by positivity) (by linarith)
  have hb : a ≤ (2 * R * (k + 1) : ℕ) := by
    dsimp [a]
    push_cast
    nlinarith
  let i : Fin (2 * R * (k + 1) + 1) :=
    ⟨⌊a⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hb)⟩
  let q : ℚ := ((i.val : ℚ) - (R : ℚ) * (k + 1)) / (k + 1)
  refine ⟨q, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hlo := Nat.floor_le ha
  have hhi := Nat.lt_floor_add_one a
  have hq : (q : ℝ) * ((k : ℝ) + 1) = (⌊a⌋₊ : ℝ) - (R : ℝ) * ((k : ℝ) + 1) := by
    dsimp [q, i]
    push_cast
    exact div_mul_cancel₀ _ hk.ne'
  have hnonneg : 0 ≤ x - (q : ℝ) := by
    apply (mul_nonneg_iff_of_pos_right hk).mp
    dsimp [a] at hlo
    nlinarith
  rw [abs_of_nonneg hnonneg]
  apply (le_div_iff₀ hk).mpr
  dsimp [a] at hhi
  nlinarith

/-- All coordinate tuples of rational grid points. -/
def vertexGrid (d R k : ℕ) : List (RationalPoint d) :=
  selections (fun _ : Fin d => coordinateGrid R k)

theorem mem_vertexGrid {d R k : ℕ} (v : RationalPoint d) :
    v ∈ vertexGrid d R k ↔ ∀ i, v i ∈ coordinateGrid R k := mem_selections _ _

theorem zero_mem_vertexGrid (d R k : ℕ) : (0 : RationalPoint d) ∈ vertexGrid d R k :=
  Iff.mpr (mem_vertexGrid 0) (fun _ => zero_mem_coordinateGrid R k)

theorem vertexGrid_bounded {d R k : ℕ} {v : RationalPoint d}
    (hv : v ∈ vertexGrid d R k) (i : Fin d) : |v i| ≤ (R : ℚ) :=
  abs_le_of_mem_coordinateGrid (Iff.mp (mem_vertexGrid v) hv i)

theorem exists_vertexGrid_near {d R k : ℕ} {x : Space d}
    (hx : x ∈ Icc (fun _ => -(R : ℝ)) (fun _ => (R : ℝ))) :
    ∃ v ∈ vertexGrid d R k, dist x (realPoint v) ≤ 1 / ((k : ℝ) + 1) := by
  choose v hv hdist using fun i => exists_coordinateGrid_near (R := R) (k := k)
    (x := x i) ⟨hx.1 i, hx.2 i⟩
  refine ⟨v, Iff.mpr (mem_vertexGrid v) hv, ?_⟩
  exact (dist_pi_le_iff (by positivity)).mpr
    (fun i => by simpa only [Real.dist_eq, realPoint] using hdist i)

/-- All finite vertex-list candidates. Membership is an executable rational
list predicate, and every candidate is a nonempty actual body. -/
def candidates (d R k : ℕ) : List (List (RationalPoint d)) :=
  (vertexGrid d R k).sublists.filter (fun L => 0 ∈ L)

theorem mem_candidates {d R k : ℕ} (L : List (RationalPoint d)) :
    L ∈ candidates d R k ↔ L.Sublist (vertexGrid d R k) ∧ 0 ∈ L := by
  simp [candidates, List.mem_sublists]

theorem candidate_bounded {d R k : ℕ} (L : List (RationalPoint d))
    (hL : L ∈ candidates d R k) :
    (body L (Iff.mp (mem_candidates L) hL).2 : Set (Space d)) ⊆
      Icc (fun _ => -(R : ℝ)) (fun _ => (R : ℝ)) := by
  apply body_subset_box L _ (R : ℚ)
  intro v hv i
  exact vertexGrid_bounded ((Iff.mp (mem_candidates L) hL).1.subset hv) i

/-- Quantitative completeness of the finite rational body enumeration. -/
theorem exists_candidate_near {d R k : ℕ} (K : Body d)
    (h0 : (0 : Space d) ∈ K)
    (hbox : (K : Set (Space d)) ⊆ Icc (fun _ => -(R : ℝ)) (fun _ => (R : ℝ))) :
    ∃ L, ∃ hL : L ∈ candidates d R k,
      dist K (body L (Iff.mp (mem_candidates L) hL).2) ≤ 1 / ((k : ℝ) + 1) := by
  classical
  let ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε : 0 ≤ ε := by positivity
  let P : RationalPoint d → Prop := fun v => ∃ x ∈ K, dist (realPoint v) x ≤ ε
  let L : List (RationalPoint d) := (vertexGrid d R k).filter (fun v => P v)
  have hL0 : (0 : RationalPoint d) ∈ L := by
    apply List.mem_filter.mpr
    refine ⟨zero_mem_vertexGrid d R k, ?_⟩
    simp only [decide_eq_true_eq]
    exact ⟨0, h0, by simpa only [realPoint_zero, dist_self] using hε⟩
  have hL : L ∈ candidates d R k :=
    Iff.mpr (mem_candidates L) ⟨List.filter_sublist, hL0⟩
  let Q := body L hL0
  have hQ : (Q : Set (Space d)) ⊆ (K : Set (Space d)) + closedBall 0 ε := by
    apply convexHull_min _ (K.convex.add (convex_closedBall _ _))
    rintro y ⟨v, hv, rfl⟩
    have hv' : v ∈ vertexGrid d R k ∧ P v := by
      simpa only [L, List.mem_filter, decide_eq_true_eq, Set.mem_ofPred_eq] using hv
    obtain ⟨x, hx, hdist⟩ := hv'.2
    refine ⟨x, hx, realPoint v - x, ?_, by dsimp only; rw [add_comm, sub_add_cancel]⟩
    simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hdist
  refine ⟨L, hL, ?_⟩
  change hausdorffDist (K : Set (Space d)) (Q : Set (Space d)) ≤ ε
  apply hausdorffDist_le_of_mem_dist hε
  · intro x hx
    obtain ⟨v, hv, hdist⟩ := exists_vertexGrid_near (hbox hx)
    have hvm : v ∈ L := by
      apply List.mem_filter.mpr
      refine ⟨hv, ?_⟩
      simp only [decide_eq_true_eq]
      exact ⟨x, hx, by rwa [dist_comm]⟩
    exact ⟨realPoint v, subset_convexHull ℝ _ ⟨v, hvm, rfl⟩, hdist⟩
  · intro y hy
    obtain ⟨x, hx, z, hz, rfl⟩ := hQ hy
    refine ⟨x, hx, ?_⟩
    simpa only [mem_closedBall, dist_eq_norm, sub_zero, add_sub_cancel_left] using hz

/-- All candidate tuples, generated by the same finite-list product algorithm. -/
def candidateTuples (n d R k : ℕ) : List (Fin n → List (RationalPoint d)) :=
  selections (fun _ : Fin n => candidates d R k)

theorem mem_candidateTuples {n d R k : ℕ} (L : Fin n → List (RationalPoint d)) :
    L ∈ candidateTuples n d R k ↔ ∀ i, L i ∈ candidates d R k := mem_selections _ _

end VolumePolynomials.RationalHulls

end RationalGridBodies

@[expose] public section VolumeLipschitz

noncomputable section

/-!
# An explicit volume modulus on a bounded box

Coefficient nonnegativity bounds the volume added by a small Minkowski summand.
Hausdorff distance in `Space d` is the supremum norm, so its unit ball is a cube.
Combining these facts gives a rational uniform modulus for the effective nets.
This follows polynomiality; the qualitative continuity used to prove
polynomiality was established independently by dominated convergence.
-/

open Set MeasureTheory Finset Metric
open scoped Pointwise BigOperators

namespace VolumePolynomials

/-- Closed coordinate cube [−1,1]ᵈ as a convex body. -/
def coordinateCube (d : ℕ) : Body d where
  carrier := Icc (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ))
  convex' := convex_Icc _ _
  isCompact' := isCompact_Icc
  nonempty' := ⟨0, ⟨fun _ => neg_nonpos.mpr zero_le_one, fun _ => zero_le_one⟩⟩

/-- Every nonconstant power of a number in `[0,1]` is bounded by that number. -/
theorem bodyVolume_add_smul_sub_le {d : ℕ} (K L : Body d) {h : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    bodyVolume (K + h • L) - bodyVolume K ≤ h * bodyVolume (K + L) := by
  obtain ⟨c, hc, hr⟩ := exists_nonnegative_volume_polynomial ![K, L]
  have heval (s : ℝ) (hs : 0 ≤ s) :
      (∑ α : MultiIndex 2 d, c α * s ^ (α.val 1 : ℕ)) = bodyVolume (K + s • L) := by
    have hnonneg : ∀ i : Fin 2, 0 ≤ (![1, s] : Fin 2 → ℝ) i := by
      intro i
      fin_cases i <;> simp [hs]
    simpa [evaluate, volumeFunction, weightedSum, Fin.sum_univ_two,
      Fin.prod_univ_two] using hr ![1, s] hnonneg
  have heval0 : (∑ α : MultiIndex 2 d, c α * (0 : ℝ) ^ (α.val 1 : ℕ)) = bodyVolume K := by
    simpa only [body_zero_smul, add_zero] using heval 0 le_rfl
  have heval1 : (∑ α : MultiIndex 2 d, c α) = bodyVolume (K + L) := by
    simpa only [one_pow, mul_one, one_smul] using heval 1 zero_le_one
  rw [← heval h hh0, ← heval0, ← heval1, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro α _
  by_cases hk : (α.val 1 : ℕ) = 0
  · simpa only [hk, pow_zero, mul_one, sub_self] using mul_nonneg hh0 (hc α)
  · simp only [zero_pow hk, mul_zero, sub_zero]
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (pow_le_of_le_one hh0 hh1 hk) (hc α)

/-- Hausdorff control gives literal Minkowski containment in the coordinate cube. -/
theorem body_le_add_coordinateCube_of_dist_le {d : ℕ} (K L : Body d)
    {h : ℝ} (hh : 0 ≤ h) (hKL : dist K L ≤ h) : K ≤ L + h • coordinateCube d := by
  rcases hh.eq_or_lt with heq | hpos
  · have hz : h = 0 := heq.symm
    rw [hz] at hKL ⊢
    have hsame : K = L := dist_le_zero.mp hKL
    rw [hsame, body_zero_smul, add_zero]
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty x
    have hnorm : ‖x - y‖ ≤ h := by
      rw [← dist_eq_norm, ← hxy]
      exact (infDist_le_hausdorffDist_of_mem hx ConvexBody.hausdorffEDist_ne_top).trans hKL
    let u : Space d := h⁻¹ • (x - y)
    have hu : u ∈ coordinateCube d := by
      have habs : ∀ i, |u i| ≤ 1 := by
        intro i
        have hi : |(x - y) i| ≤ h := by
          calc
            |(x - y) i| = ‖(x - y) i‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) i
            _ ≤ h := hnorm
        change |h⁻¹ * (x - y) i| ≤ 1
        rw [abs_mul, abs_inv, abs_of_pos hpos]
        calc
          h⁻¹ * |(x - y) i| ≤ h⁻¹ * h :=
            mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hpos.le)
          _ = 1 := inv_mul_cancel₀ hpos.ne'
      exact ⟨fun i => (abs_le.mp (habs i)).1, fun i => (abs_le.mp (habs i)).2⟩
    have hscaled : h • u = x - y := by
      simp only [u, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    exact Set.mem_add.mpr ⟨y, hy, x - y, ⟨u, hu, hscaled⟩, by abel⟩

theorem bodyVolume_add_coordinateCube_le {d : ℕ} (K : Body d) {R : ℝ}
    (hR : 0 ≤ R) (hK : (K : Set (Space d)) ⊆ Icc (fun _ => -R) (fun _ => R)) :
    bodyVolume (K + coordinateCube d) ≤ (2 * R + 2) ^ d := by
  have hsub : ((K + coordinateCube d : Body d) : Set (Space d)) ⊆
      Icc (fun _ => -(R + 1)) (fun _ => R + 1) := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hx' := hK hx
    change y ∈ Icc (fun _ : Fin d => (-1 : ℝ)) (fun _ => (1 : ℝ)) at hy
    constructor
    · intro i
      change -(R + 1) ≤ x i + y i
      linarith [hx'.1 i, hy.1 i]
    · intro i
      change x i + y i ≤ R + 1
      linarith [hx'.2 i, hy.2 i]
  have hbound := measureReal_mono hsub
    (show volume (Icc (fun _ : Fin d => -(R + 1)) (fun _ => R + 1)) ≠ ⊤ from
      isCompact_Icc.measure_lt_top.ne)
  have hbox : volume.real (Icc (fun _ : Fin d => -(R + 1)) (fun _ => R + 1)) =
      (2 * R + 2) ^ d := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal
      (show (fun _ : Fin d => -(R + 1)) ≤ (fun _ => R + 1) from
        fun _ => by linarith)]
    simp only [show R + 1 - -(R + 1) = 2 * R + 2 by ring,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact hbound.trans_eq hbox

/-- Explicit uniform continuity of volume on all convex bodies in the box,
including arbitrarily thin and lower-dimensional ones. -/
theorem abs_bodyVolume_sub_le_of_dist_le {d : ℕ} (K L : Body d) {R h : ℝ}
    (hR : 0 ≤ R) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hK : (K : Set (Space d)) ⊆ Icc (fun _ => -R) (fun _ => R))
    (hL : (L : Set (Space d)) ⊆ Icc (fun _ => -R) (fun _ => R))
    (hKL : dist K L ≤ h) :
    |bodyVolume K - bodyVolume L| ≤ h * (2 * R + 2) ^ d := by
  have hforward : bodyVolume K - bodyVolume L ≤ h * (2 * R + 2) ^ d := by
    calc
      _ ≤ bodyVolume (L + h • coordinateCube d) - bodyVolume L :=
        sub_le_sub_right (bodyVolume_mono (body_le_add_coordinateCube_of_dist_le K L hh0 hKL)) _
      _ ≤ h * bodyVolume (L + coordinateCube d) := bodyVolume_add_smul_sub_le L _ hh0 hh1
      _ ≤ h * (2 * R + 2) ^ d :=
        mul_le_mul_of_nonneg_left (bodyVolume_add_coordinateCube_le L hR hL) hh0
  have hreverse : bodyVolume L - bodyVolume K ≤ h * (2 * R + 2) ^ d := by
    calc
      _ ≤ bodyVolume (K + h • coordinateCube d) - bodyVolume K :=
        sub_le_sub_right (bodyVolume_mono (body_le_add_coordinateCube_of_dist_le L K hh0
          (by rwa [dist_comm]))) _
      _ ≤ h * bodyVolume (K + coordinateCube d) := bodyVolume_add_smul_sub_le K _ hh0 hh1
      _ ≤ h * (2 * R + 2) ^ d :=
        mul_le_mul_of_nonneg_left (bodyVolume_add_coordinateCube_le K hR hK) hh0
  exact abs_le.mpr ⟨by linarith, hforward⟩

end VolumePolynomials

end
end VolumeLipschitz

@[expose] public section CoefficientModulus

/-!
# A rational modulus for all ordinary coefficients

The coefficient map is controlled by the literal Hausdorff distances of the
input bodies. The constants are explicit rational expressions in the dimension,
number of bodies, box radius, and rational interpolation data. No effective
modulus is inferred merely from qualitative compactness or continuity.
-/

open Set Finset MeasureTheory Metric
open scoped Pointwise BigOperators

namespace VolumePolynomials

section Geometry

theorem exists_near_weightedSum {n d : ℕ} (K L : Fin n → Body d)
    (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) {ε : ℝ}
    (hKL : ∀ i, dist (K i) (L i) ≤ ε) {x : Space d}
    (hx : x ∈ weightedSum K t) :
    ∃ y ∈ weightedSum L t, dist x y ≤ ε * ∑ i, t i := by
  classical
  obtain ⟨a, ha, hax⟩ := (mem_sum_body (fun i => t i • K i) x).mp hx
  have hpoints : ∀ i, ∃ p ∈ K i, t i • p = a i := by
    intro i
    exact Set.mem_smul_set.mp (ha i)
  choose p hp hpa using hpoints
  choose q hq hdist using fun i =>
    (L i).isCompact.exists_infDist_eq_dist (L i).nonempty (p i)
  have hpq : ∀ i, dist (p i) (q i) ≤ ε := by
    intro i
    rw [← hdist i]
    exact (infDist_le_hausdorffDist_of_mem (hp i)
      ConvexBody.hausdorffEDist_ne_top).trans (hKL i)
  have hpx : ∑ i, t i • p i = x := by
    simpa only [hpa] using hax
  refine ⟨∑ i, t i • q i, (mem_sum_body _ _).mpr
    ⟨fun i => t i • q i, fun i => ⟨q i, hq i, rfl⟩, rfl⟩, ?_⟩
  rw [← hpx, dist_eq_norm, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖t i • p i - t i • q i‖ := norm_sum_le _ _
    _ = ∑ i, t i * dist (p i) (q i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (ht i), dist_eq_norm]
    _ ≤ ∑ i, t i * ε := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hpq i) (ht i)
    _ = ε * ∑ i, t i := by rw [← Finset.sum_mul, mul_comm]

theorem dist_weightedSum_le {n d : ℕ} (K L : Fin n → Body d)
    (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) {ε : ℝ} (hε : 0 ≤ ε)
    (hKL : ∀ i, dist (K i) (L i) ≤ ε) :
    dist (weightedSum K t) (weightedSum L t) ≤ ε * ∑ i, t i := by
  change hausdorffDist (weightedSum K t : Set (Space d))
    (weightedSum L t : Set (Space d)) ≤ _
  exact hausdorffDist_le_of_mem_dist (mul_nonneg hε (Finset.sum_nonneg fun i _ => ht i))
    (fun _ hx => exists_near_weightedSum K L t ht hKL hx)
    (fun _ hy => exists_near_weightedSum L K t ht
      (fun i => by simpa only [dist_comm] using hKL i) hy)

theorem weightedSum_subset_box {n d : ℕ} (K : Fin n → Body d)
    (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) {R : ℝ}
    (hK : ∀ i, (K i : Set (Space d)) ⊆ Icc (fun _ => -R) (fun _ => R)) :
    (weightedSum K t : Set (Space d)) ⊆
      Icc (fun _ => -(R * ∑ i, t i)) (fun _ => R * ∑ i, t i) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := (mem_sum_body (fun i => t i • K i) x).mp hx
  have hpoints : ∀ i, ∃ p ∈ K i, t i • p = a i := by
    intro i
    exact Set.mem_smul_set.mp (ha i)
  choose p hp hpa using hpoints
  have hupper (j : Fin d) : (∑ i, a i) j ≤ R * ∑ i, t i := by
    simp only [Finset.sum_apply, ← hpa, Pi.smul_apply, smul_eq_mul]
    calc
      _ ≤ ∑ i, t i * R := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left ((hK i (hp i)).2 j) (ht i)
      _ = R * ∑ i, t i := by rw [← Finset.sum_mul, mul_comm]
  have hlower (j : Fin d) : -(R * ∑ i, t i) ≤ (∑ i, a i) j := by
    simp only [Finset.sum_apply, ← hpa, Pi.smul_apply, smul_eq_mul]
    calc
      _ = ∑ i, t i * -R := by rw [← Finset.sum_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left ((hK i (hp i)).1 j) (ht i)
  exact ⟨hlower, hupper⟩

end Geometry

/-- One strict rational bound for the sum of every interpolation weight vector. -/
def interpolationWeightBound (n d : ℕ) : ℚ :=
  1 + ∑ j : Fin (interpolationSize n d), ∑ i : Fin n, interpolationWeight j i

theorem interpolationWeightBound_pos (n d : ℕ) : 0 < interpolationWeightBound n d := by
  exact add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
      (interpolationWeight_pos j i).le)

theorem interpolationWeight_sum_le {n d : ℕ} (j : Fin (interpolationSize n d)) :
    (∑ i : Fin n, interpolationWeight j i) ≤ interpolationWeightBound n d := by
  apply (Finset.single_le_sum
    (fun k _ => Finset.sum_nonneg fun i _ => (interpolationWeight_pos k i).le)
    (Finset.mem_univ j)).trans
  exact le_add_of_nonneg_left zero_le_one

/-- Entirely rational coefficient-modulus constant for bodies in `[-R,R]^d`. -/
def coefficientModulus (n d : ℕ) (R : ℚ) : ℚ :=
  coefficientExtractionBound n d * interpolationWeightBound n d *
    (2 * R * interpolationWeightBound n d + 2) ^ d

/-- Uniform coefficient control, including lower-dimensional bodies. The only
smallness restriction is on the approximation error, not on the geometry. -/
theorem Realizes.coefficient_sub_le_of_dist_le {n d : ℕ}
    {K L : Fin n → Body d} {c c' : Coefficients n d}
    (hc : Realizes K c) (hc' : Realizes L c') (R : ℚ) (hR : 0 ≤ R)
    (hK : ∀ i, (K i : Set (Space d)) ⊆ Icc (fun _ => -(R : ℝ)) (fun _ => (R : ℝ)))
    (hL : ∀ i, (L i : Set (Space d)) ⊆ Icc (fun _ => -(R : ℝ)) (fun _ => (R : ℝ)))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : ε * (interpolationWeightBound n d : ℝ) ≤ 1)
    (hKL : ∀ i, dist (K i) (L i) ≤ ε) (α : MultiIndex n d) :
    |c α - c' α| ≤ ε * (coefficientModulus n d R : ℝ) := by
  let T : ℝ := interpolationWeightBound n d
  have hT : 0 < T := by
    dsimp [T]
    exact_mod_cast interpolationWeightBound_pos n d
  have hR' : 0 ≤ (R : ℝ) := by exact_mod_cast hR
  have hη : 0 ≤ ε * T * (2 * (R : ℝ) * T + 2) ^ d := by positivity
  have hsamples : ∀ j : Fin (interpolationSize n d),
      |evaluate c (fun i => (interpolationWeight j i : ℝ)) -
        evaluate c' (fun i => (interpolationWeight j i : ℝ))| ≤
          ε * T * (2 * (R : ℝ) * T + 2) ^ d := by
    intro j
    let t : Fin n → ℝ := fun i => interpolationWeight j i
    have ht : ∀ i, 0 ≤ t i := by
      intro i
      dsimp [t]
      exact_mod_cast (interpolationWeight_pos j i).le
    have hsum : ∑ i, t i ≤ T := by
      dsimp [t, T]
      exact_mod_cast interpolationWeight_sum_le j
    have hbox : ∀ P : Fin n → Body d,
        (∀ i, (P i : Set (Space d)) ⊆ Icc (fun _ => -(R : ℝ)) (fun _ => (R : ℝ))) →
        (weightedSum P t : Set (Space d)) ⊆
          Icc (fun _ => -((R : ℝ) * T)) (fun _ => (R : ℝ) * T) := by
      intro P hP x hx
      obtain ⟨hlo, hhi⟩ := weightedSum_subset_box P t ht hP hx
      have hbound := mul_le_mul_of_nonneg_left hsum hR'
      exact ⟨fun k => (neg_le_neg hbound).trans (hlo k),
        fun k => (hhi k).trans hbound⟩
    rw [hc _ ht, hc' _ ht]
    simpa only [volumeFunction, mul_assoc] using
      abs_bodyVolume_sub_le_of_dist_le (weightedSum K t) (weightedSum L t)
      (mul_nonneg hR' hT.le) (mul_nonneg hε hT.le) hsmall
      (hbox K hK) (hbox L hL)
      ((dist_weightedSum_le K L t ht hε hKL).trans
        (mul_le_mul_of_nonneg_left hsum hε))
  have h := abs_coefficient_sub_le_of_samples c c' hη hsamples α
  convert h using 1
  simp only [coefficientModulus, Rat.cast_mul, Rat.cast_pow, Rat.cast_add,
    Rat.cast_ofNat]
  dsimp [T]
  ring

end VolumePolynomials

end CoefficientModulus

end Papers.HeineShephard
