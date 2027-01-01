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

public import Papers.HeineShephard.Five.BoundedHull
public import Papers.HeineShephard.Five.SummandWitness

/-!
# Integral test polytopes of bounded height

A basis of bounded feasible arrays gives a spanning family of tests.
The maximizer used to read a given support depends only on Q and
the functional, so all supports are linear in the same arrays.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Module
open scoped Pointwise
namespace Papers.HeineShephard.Comparison

open VolumePolynomials PolytopeGeometry

variable {d n m s : ℕ} {S : Set (Space d)}

open BodySupport Matrix OAI.Paper092
namespace SummandRows

variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] {q : ι → Fin d → ℤ}
variable {Q : Fan d} {H : ℕ}

/-- A uniform bit budget for the vertex coordinates of a spanning family. -/
def testBits (n d H : ℕ) :=
  IntegralCone.bits (n * d + n * d + (1 + n * (n * n))) (n * (n * (d + 1))) (H + 1) + 1

omit [DecidableEq ι] in
theorem bounded_hull {x : Column ι d → ℝ} {e : ℕ}
    (h : ∀ i, ∃ z : ℤ, x i = z ∧ |z| ≤ (2 : ℤ) ^ e) :
    BoundedHull (hull x : Set (Space d)) (2 ^ (e + 1)) := by
  choose z hz hb using h
  refine BoundedHull.of_vertices (finite_range (point x)) ?_ ?_
  · rintro _ ⟨i, rfl⟩
    refine ⟨fun k => z (.inl (.inl (i, k))) - z (.inl (.inr (i, k))), ?_⟩
    ext k
    simp [point, hz]
  · rintro _ ⟨i, rfl⟩ k
    rw [point, hz, hz]
    have h' (i) : |(z i : ℝ)| ≤ (2 : ℝ) ^ e := by exact_mod_cast hb i
    exact (abs_sub _ _).trans ((add_le_add (h' _) (h' _)).trans_eq (by push_cast; ring))

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
private theorem point_sum (X : Fin m → Column ι d → ℝ) (a : Fin m → ℝ) (i : ι) :
    point (∑ j, a j • X j) i = ∑ j, a j • point (X j) i := by
  ext k
  simp only [point, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib]

/-- The selected arrays suffice whenever they span every feasible array. -/
theorem spanning_of_arrays (hd : 0 < d)
    (hq : (Q.body : Set (Space d)) = convexHull ℝ (range (latticeCast d ∘ q)))
    {X : Fin m → Column ι d → ℝ} (hX : ∀ i, Feasible q (X i))
    (hs : ∀ x, Feasible q x → x ∈ Submodule.span ℝ (range X)) :
    Spanning Q (fun i => hull (X i)) := by
  let B := fun i => hull (X i)
  refine ⟨fun i => (hX i).test hq, fun P hp => ?_⟩
  obtain ⟨x, hx, hsup⟩ := encode hd hq hp
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hs x hx)
  let b := fun i => max 0 (-a i)
  have hb' (i) : 0 ≤ b i := le_max_left _ _
  have ha' (i) : 0 ≤ a i + b i := neg_le_iff_add_nonneg'.mp (le_max_right _ _)
  let L := weightedSum B (fun i => a i + b i)
  let R := P + weightedSum B b
  refine ⟨fun i => a i + b i, b, ha', hb', ConvexBody.ext ?_⟩
  apply SupportGeometry.eq_of_support_eq L.isCompact L.nonempty L.convex
    R.isCompact R.nonempty R.convex
  intro u
  obtain ⟨i, hi⟩ := maximum hq u
  have he : ∑ j, a j * support (B j) u = support P u := by
    have hu (j) : support (B j) u = u (point (X j) i) := ((hX j).support_eq hq u i hi).symm
    rw [← hsup u i hi, ← ha, point_sum, map_sum]
    simp only [hu, map_smul, smul_eq_mul]
  change support (weightedSum B _) u = support (P + weightedSum B b) u
  rw [support_add, support_weighted B ha', support_weighted B hb']
  simp only [add_mul, Finset.sum_add_distrib, he]

end SummandRows

end Papers.HeineShephard.Comparison

end

end
