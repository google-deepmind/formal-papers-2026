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

public import Papers.HeineShephard.Approximation.Endpoints
public import Papers.HeineShephard.Five.MatrixSystem
public import Papers.HeineShephard.Five.RationalMajorants
public import Papers.HeineShephard.Five.VertexCertificate

/-!
# The coefficient-only levels in §5.4

The family `matrixLevel` imposes every matrix condition from level one
through level `s`. The positivity certificate needs only one level.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials CoeffSpace Approximation MvPolynomial

variable {n d s : ℕ} {c : Coefficients n d}

/-- The vertex sets at level `s`, with multiple vertices permitted in a test. -/
def gridPieces (n d s : ℕ) := pieces (majorants n d s) s

theorem finite_gridPieces (n d s : ℕ) : (gridPieces n d s).Finite :=
  pieces_finite (finite_majorants n d s) s

private theorem rational_data (g : Coefficients n d) (hg : g ∈ majorants n d s)
    (i : MultiIndex n d) : g i ∈ rationalScalars := by
  obtain ⟨q, hq⟩ := rational_majorants g hg i
  exact ⟨q, by simp [hq]⟩

/-- Each piece has a finite vertex set consisting of rational vectors. -/
theorem finite_rational_vertices (hn : 0 < n) {S : Set (Coefficients n d)}
    (hS : S ∈ gridPieces n d s) : S.Finite ∧
      ∀ x ∈ S, ∀ i, ∃ q : ℚ, x i = q := by
  let : Nonempty (MultiIndex n d) := ⟨pureIndex d ⟨0, hn⟩⟩
  refine ⟨piece_finite hS, fun x hx i => ?_⟩
  obtain ⟨q, he⟩ := piece_rational rational_data hS hx i
  exact ⟨q, he.symm⟩

/-- Equation (5.7) for the comparison level itself. -/
theorem grid_matrix_bounds (hn : 0 < n) (hd : 0 < d) (hs : 0 < s) :
    level n d hs ⊆ {x | InSimplex x ∧ outer x x ∈ matrixHull (gridPieces n d s)} ∧
    {x | InSimplex x ∧ outer x x ∈ matrixHull (gridPieces n d s)} ⊆
      {x | Near x ((16 * (d : ℝ)^3 + 1) / s)} := by
  let : Nonempty (MultiIndex n d) := ⟨pureIndex d ⟨0, hn⟩⟩
  have hb := matrix_bounds hs (majorants n d s)
    (fun _ hx hg => GridOuter.near hd ⟨hx, hg⟩)
  constructor
  · intro x hx
    obtain ⟨hsim, hg⟩ := level_subset_gridOuter hn hd hx
    exact ⟨hsim, (hb _ hsim).1 hg⟩
  · rintro x ⟨hsim, hx⟩
    exact (hb _ hsim).2 hx

/-- The cumulative set E* in the manuscript. -/
def matrixLevel (n d s : ℕ) : Set (Coefficients n d) :=
  {x | InSimplex x ∧ ∀ t < s, outer x x ∈ matrixHull (gridPieces n d (t + 1))}

theorem matrixLevel_antitone (n d : ℕ) : Antitone (matrixLevel n d) :=
  fun _ _ h _ hx => ⟨hx.1, fun t ht => hx.2 t (ht.trans_le h)⟩

theorem level_subset_matrixLevel (hn : 0 < n) (hd : 0 < d) (hs : 0 < s) :
    level n d hs ⊆ matrixLevel n d s := by
  intro x hx
  refine ⟨((grid_matrix_bounds hn hd hs).1 hx).1, fun t ht => ?_⟩
  exact ((grid_matrix_bounds hn hd (Nat.succ_pos t)).1
    (level_antitone (Nat.succ_pos t) hs ht hx)).2

theorem matrixLevel_intersection (hn : 0 < n) (hd : 0 < d) :
    (⋂ t : ℕ, matrixLevel n d (t + 1)) = Normalized n d := by
  ext x
  rw [Set.mem_iInter]
  constructor
  · intro hx
    apply mem_of_eventually_near hd (L := 16 * (d : ℝ) ^ 3 + 1)
    refine Filter.Eventually.of_forall fun t => ?_
    have h := hx t
    have hb := (grid_matrix_bounds hn hd (Nat.succ_pos t)).2
      (show InSimplex x ∧ outer x x ∈ matrixHull (gridPieces n d (t + 1)) from
        ⟨h.1, h.2 _ (Nat.lt_succ_self t)⟩)
    simpa [eps_eq, div_eq_mul_inv] using hb
  · intro hx t
    exact level_subset_matrixLevel hn hd (Nat.succ_pos t)
      (normalized_subset_level hd (Nat.succ_pos t) hx)

/-- A finite system of homogeneous rational quadratics without auxiliary variables. -/
theorem matrixLevel_quadratics (hn : 0 < n) (d s : ℕ) :
    ∃ Q : List (MvPolynomial (MultiIndex n d) ℚ), (∀ p ∈ Q, p.IsHomogeneous 2) ∧
      ∀ x, x ∈ matrixLevel n d s ↔ InSimplex x ∧ ∀ p ∈ Q, 0 ≤ eval₂ (algebraMap ℚ ℝ) x p := by
  let : Nonempty (MultiIndex n d) := ⟨pureIndex d ⟨0, hn⟩⟩
  choose Q hQ he using fun t : ℕ =>
    matrix_system (t + 1) (finite_majorants n d (t + 1)) rational_data
  refine ⟨(List.range s).flatMap Q, ?_, ?_⟩
  · intro p hp
    obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp hp
    exact hQ t p ht
  · intro x
    change InSimplex x ∧ _ ↔ _
    refine and_congr_right fun hx => ?_
    simp only [List.forall_mem_flatMap, List.mem_range, gridPieces, he _ x hx.2]

/-- The finite polarization certificate for every rational polynomial,
including constants. The order can always be taken positive. -/
theorem vertex_certificate (hn : 0 < n) (hd : 0 < d) (p : MvPolynomial (MultiIndex n d) ℚ) :
    ∃ F : PolarForm (MultiIndex n d) (p.totalDegree + 1), Polarizes p F ∧
      ((∀ x ∈ Normalized n d, 0 < eval₂ (algebraMap ℚ ℝ) x p) ↔
        ∃ s : ℕ, 0 < s ∧ VertexPositive (gridPieces n d s) F) := by
  let : Nonempty (MultiIndex n d) := ⟨pureIndex d ⟨0, hn⟩⟩
  obtain ⟨F, hf⟩ := exists_polarization p (Nat.le_succ p.totalDegree)
  refine ⟨F, hf, hf.certificate hd (majorants n d) ?_ ?_⟩
  · intro s hs x hx
    exact (level_subset_gridOuter hn hd (normalized_subset_level hd hs hx)).2
  · exact fun _ _ _ hx hg => GridOuter.near hd ⟨hx, hg⟩

end Papers.HeineShephard.Comparison
end
