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

public import Papers.HeineShephard.Decidability.HeightDecision
public import Papers.HeineShephard.Decidability.PolytopeSearch.Enumeration
public import Papers.HeineShephard.Decidability.Threshold
public import Papers.HeineShephard.Five.Cones
public import Papers.HeineShephard.Five.CubicOrder
public import Papers.HeineShephard.Five.EuclideanComparison
public import Papers.HeineShephard.Five.ExactSize
public import Papers.HeineShephard.Five.GridSystem
public import Papers.HeineShephard.Five.Limits
public import Papers.HeineShephard.Five.MatrixVariance
public import Papers.HeineShephard.Five.Midpoint
public import Papers.HeineShephard.Five.MinkowskiDefect
public import Papers.HeineShephard.Five.Solution
public import Papers.HeineShephard.Five.SpecialCases
public import Papers.HeineShephard.Forcing.CutPaths
public import Papers.HeineShephard.Forcing.Expectations
public import Papers.HeineShephard.Forcing.FourBodies
public import Papers.HeineShephard.Forcing.FurtherDimensions
public import Papers.HeineShephard.Forcing.Hessian
public import Papers.HeineShephard.Forcing.UnboundedSides
public import Papers.HeineShephard.Foundations.Classification
public import Papers.HeineShephard.Four.Attainment
public import Papers.HeineShephard.Four.CornerChains
public import Papers.HeineShephard.Four.ExactSides
public import Papers.HeineShephard.Four.FigureTwo
public import Papers.HeineShephard.Four.Lift
public import Papers.HeineShephard.Four.LogMoment
public import Papers.HeineShephard.Four.Multiply
public import Papers.HeineShephard.Four.OptimalCut
public import Papers.HeineShephard.Four.Parallelograms
public import Papers.HeineShephard.Four.ZonotopeLocus
public import Papers.HeineShephard.Lorentzian.Classification
public import Papers.HeineShephard.Lorentzian.Reverse
public import Papers.HeineShephard.Semialgebraicity.IntegerTheory
public import Papers.HeineShephard.Three.AlgebraicVertices
public import Papers.HeineShephard.Three.Consequences
public import Papers.HeineShephard.Three.DegreeObstruction
public import Papers.HeineShephard.Three.Diagonals
public import Papers.HeineShephard.Three.DirectionalLengths
public import Papers.HeineShephard.Three.FigureOne
public import Papers.HeineShephard.Three.LatticeObstruction
public import Papers.HeineShephard.Three.OffDiagonal
public import Papers.HeineShephard.Three.Pentagon
public import Papers.HeineShephard.Three.ProjectionCriterion
public import Papers.HeineShephard.Two.CubicPlanes
public import Papers.HeineShephard.VolumePolynomial.RationalSimplices

/-!
# The Heine–Shephard problem

The variables index compact, nonempty convex bodies in dimension d.
In the ordinary monomial basis, a mixed volume is multiplied by the number
of words having the prescribed multiplicities.
-/

@[expose] public section

namespace Papers.HeineShephard

open VolumePolynomials MixedVolume.CoefficientCoding

variable {n d : ℕ}

/-- Theorem 1. Both the number of bodies and the ambient dimension are positive. -/
theorem semialgebraic_iff_two (hn : 0 < n) (hd : 0 < d) :
    TauCeti.IsSemialgebraic (VolumeLocus n d) ↔ n ≤ 2 ∨ d ≤ 2 :=
  (semialgebraic_iff hn hd).trans min_le_iff

/-- Theorem 3.1. The split in the ordered Gram factorisation allows either
block to be empty. Every supplied factorisation gives a polygonal witness. -/
theorem planar_realization (hn : 0 < n) {B : Planar.Mat n} (hb : B.IsSymm) (hne : B ≠ 0) :
    (Planar.IsMixedArea B ↔
      ∃ k : ℕ, 0 < k ∧ k ≤ (B.rank + 2).choose 2 - 2 ∧ Planar.PositiveGram B k) ∧
    ∀ k, Planar.PositiveGram B k → Planar.PolygonWitness B (k + 2) :=
  ⟨Planar.positiveGram_iff hn hb hne, fun _ h => h.polygon⟩

/-- Theorem 4.1. The logarithmic gap for the printed three-body cubic holds at
every real aspect ratio greater than one. -/
theorem logarithmic_gap {R : ℝ} (hR : 1 < R) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧
      ∀ ε : ℝ, 0 < ε → ε < δ →
        c * ε ^ 2 * Real.log (1 / ε) ≤ SectionFour.M R ε ∧
        SectionFour.M R ε ≤ C * ε ^ 2 * Real.log (1 / ε) :=
  SectionFour.theorem_4_1 hR

open Approximation Comparison Comparison.GridAlgorithm

/-- Theorem 2, using the comparison levels of §5.2 and the matrix levels of §5.4.
Both maxima are attained in the coefficient ℓ¹ metric. The constants are
independent of the number of bodies. -/
theorem approximations (hn : 2 ≤ n) (hd : 2 ≤ d) :
    (⋂ s : ℕ, ⋂ hs : 0 < s, level n d hs) = Normalized n d ∧
    (⋂ s : ℕ, matrixLevel n d (s + 1)) = Normalized n d ∧
    Antitone (matrixLevel n d) ∧ 0 < sharpConstant d ∧
    ∀ s : ℕ, ∀ hs : 0 < s,
      (∀ t : ℕ, ∀ ht : 0 < t, s ≤ t → level n d ht ⊆ level n d hs) ∧
      level n d hs ⊆ matrixLevel n d s ∧ matrixLevel n d s ⊆ {c | CoeffSpace.InSimplex c} ∧
      IsCompact (level n d hs) ∧ IsCompact (matrixLevel n d s) ∧
      (∃ c ∈ level n d hs, IsMaxOn distOne (level n d hs) c ∧
        sharpConstant d / s ≤ distOne c ∧ distOne c ≤ 8 * (d : ℝ)^3 / s) ∧
      (∃ c ∈ matrixLevel n d s, IsMaxOn distOne (matrixLevel n d s) c ∧
        sharpConstant d / s ≤ distOne c ∧ distOne c ≤ (16 * (d : ℝ)^3 + 1) / s) := by
  have hn' : 0 < n := by omega
  have hd' : 0 < d := by omega
  exact ⟨level_intersection n hd', matrixLevel_intersection hn' hd', matrixLevel_antitone n d,
    sharpConstant_pos hd', fun s hs =>
    ⟨fun _ ht => level_antitone hs ht, level_subset_matrixLevel hn' hd' hs, fun _ h => h.1,
      level_compact n hd' hs, matrixLevel_compact hn' d s, (proposition_5_3 hd).2 n hn s hs,
      (matrixLevel_bounds hd).2 n hn s hs⟩⟩

/-- Theorem 2(i). The generator emits a list of rational rows with both sides of
degree at most two. The polynomial bounds the row, term and column counts and
the bit lengths of each numerator and denominator. See `GridAlgorithm.extract_polytopes`
for the output from a solution. -/
theorem auxiliary_systems (n : ℕ) {s : ℕ} (hd : 0 < d) (hs : 0 < s) :
    (∀ c, c ∈ level n d hs ↔
      ∃ x, coefficients x = c ∧ Program.Rows.Holds x (system n d s)) ∧
    (∀ r ∈ system n d s, (Program.Expr.polyOf r.2.1).totalDegree ≤ 2 ∧
      (Program.Expr.polyOf r.2.2).totalDegree ≤ 2) ∧
    Program.SmallRows (2 ^ rowBits d s) (system n d s) ∧
    Program.cost (system n d s) + Fintype.card (Column n d (levelData n d s).dim) +
      rowBits d s + 2 ≤ MvPolynomial.eval ![n, s] (criterionPolynomial d) := by
  obtain ⟨h, hb, he⟩ := polynomial_criterion n hd hs
  refine ⟨he, fun _ _ => ⟨Program.Expr.degree_polyOf _, Program.Expr.degree_polyOf _⟩,
    hb, ?_⟩
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.le_add_left _ _) _) _) _) h

/-- Theorem 2(ii). The list of homogeneous rational quadratics is a computable
function of the level. Evaluation uses the input coefficients alone. -/
theorem coefficient_systems (hn : 0 < n) (d : ℕ) :
    MixedVolume.Represented.Effective (matrixSystems n d) ∧
    (∀ p, (quadratic (numbering n d) p).IsHomogeneous 2) ∧
    ∀ s c, c ∈ matrixLevel n d s ↔ CoeffSpace.InSimplex c ∧ ∀ p ∈ matrixSystems n d s,
      0 ≤ MvPolynomial.eval₂ (algebraMap ℚ ℝ) c (quadratic (numbering n d) p) :=
  effective_matrix_tests hn d

/-- Proposition 6.1. The first two bodies have exactly 2N extreme points each.
The other two are nondegenerate segments. Every pair of realizations agrees
up to a common volume-preserving map and individual translations. -/
theorem prescribed_polygons {N : ℕ} (hN : 2 ≤ N) :
    ∃ c : MultiIndex 4 3 → ℚ,
      Arithmetic.realArray c ∈ VolumeLocus 4 3 ∧
      ∀ K, Realizes K (Arithmetic.realArray c) →
        Arithmetic.Forcing.FourShapes (2 * N) K ∧
        ∀ L, Realizes L (Arithmetic.realArray c) → Arithmetic.Forcing.Equivalent K L :=
  Arithmetic.Forcing.prescribed_polygons hN

/-- Proposition 6.3. In every realization of (6.5), the second body fails
to be the convex hull of a finite set. -/
theorem rational_cubic :
    Arithmetic.realArray Arithmetic.Forcing.fiveCubic ∈ VolumeLocus 5 3 ∧
    ∀ K, Realizes K (Arithmetic.realArray Arithmetic.Forcing.fiveCubic) →
      ¬PolytopeGeometry.IsFiniteHull (K 1 : Set (Space 3)) :=
  Arithmetic.Forcing.rational_cubic

/-- Stabilization of the obstruction to realization by polytopes. -/
theorem no_polytopes (hn : 5 ≤ n) (hd : 3 ≤ d) :
    ∃ c : MultiIndex n d → ℚ, Arithmetic.realArray c ∈ VolumeLocus n d ∧
      ∀ K, Realizes K (Arithmetic.realArray c) →
        ¬∀ i, PolytopeGeometry.IsFiniteHull (K i : Set (Space d)) :=
  Arithmetic.Forcing.no_polytopes hn hd

/-- Theorem 3. For each fixed pair n, d, every recursively enumerable predicate
on a primitive recursive coding of its inputs many-one reduces to nonmembership.
The rational coefficients may have either sign. -/
theorem rational_nonmembership (hn : 17 ≤ n) (hd : 3 ≤ d) :
    REPred (fun c : ArrayCode n d => ¬Realizable c) ∧
    (∀ {α : Type*} [Primcodable α] (p : α → Prop), REPred p →
      p ≤₀ (fun c : ArrayCode n d => ¬Realizable c)) ∧
    ¬ComputablePred (@Realizable n d) := by
  have h := Arithmetic.Radix.signed_complete hn hd
  refine ⟨h.1, ?_, Arithmetic.Radix.many_undecidable hn hd⟩
  intro α _ p hp
  obtain ⟨f, hf, he⟩ := MixedVolume.Completeness.re_reduces_halting hp
  obtain ⟨g, hg, hg'⟩ := Arithmetic.Radix.nonhalting_reduction hn hd
  refine ⟨g ∘ f, hg.comp hf, fun x => ?_⟩
  exact (he x).trans (not_not.symm.trans (not_congr (hg' (f x))))

/-- Corollary 6.5. Every excluded rational point of the simplex has an integer
separator, and no computable function of its least common denominator bounds
the height of the smallest such separator. -/
theorem separator_heights (hn : 17 ≤ n) (hd : 3 ≤ d) :
    (∀ c : MultiIndex n d → ℚ, (∀ i, 0 ≤ c i) → (∑ i, c i) = 1 →
      (fun i => (c i : ℝ)) ∉ VolumeLocus n d → ∃ A, Height.Separates c A) ∧
    ¬∃ f : ℕ → ℕ, Computable f ∧ Height.Bounds n d f := by
  refine ⟨fun _ hc _ hout => Height.exists_separator (by omega) hc hout, ?_⟩
  rintro ⟨f, hf, h⟩
  exact Arithmetic.Radix.many_undecidable hn hd (Height.computable_of_bound (by omega) hf h)

end Papers.HeineShephard
