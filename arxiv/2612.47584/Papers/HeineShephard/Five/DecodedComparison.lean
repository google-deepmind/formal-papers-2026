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

public import Papers.HeineShephard.Five.DecodedGeometry

/-!
# Correctness of all substituted comparison equations

The fixed scale for each cone passes through the entire support gap,
so it can be attached to the projected volume. The reindexing sums
over exactly the same slots as the geometric test.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Module
open scoped Pointwise
namespace Papers.HeineShephard.Comparison

open VolumePolynomials PolytopeGeometry

variable {d n m s : ℕ} {S : Set (Space d)}

namespace GridAlgorithm

open Approximation.Program BodySupport CoeffSpace

variable {k : ℕ} {D : Data n m d k} {Q : Fan d} {B : Fin m → Body d}

private theorem sum_slots (K : Fin n → Body d) (A : Atoms Q n) (y : Fin n → ℝ)
    (P : Body d) :
    comparisonSum Q K A y P =
      ∑ p : Slot Q n, weight y p.2.1 * p.1.faceVolume P *
        supportGap (weightedSum K y) P (direction A p) := by
  unfold Slot
  rw [comparisonSum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..

namespace ValidData

variable (h : ValidData Q D B) (x : Column n d D.dim → ℝ)

theorem slot_face (p : Slot Q n) : (h.slot p).1 = h.face p.1 := rfl

private theorem gap (hv : RetainedData (h.vertices x) (h.atoms x)
    (fun i t => x (.width i t)) (h.heights x)) (ha : InCones Q (h.atoms x))
    (z : Sample (n + m) d) (p : Slot Q n) :
    supportGap (weightedSum (fun i => retained (h.vertices x i)) (firstWeights z))
        (weightedSum B (fun i => (z.val (Fin.natAdd n i) : ℝ))) (direction (h.atoms x) p) =
      h.scale p.1 * ((∑ i, firstWeights z i * x (.support i (h.slot p))) -
        functional x (h.slot p) (latticeCast d (D.piece z (h.face p.1)))) := by
  have hp : direction (h.atoms x) p ∈ p.1.cone := ha _ _ _
  have hn : ∀ i, 0 ≤ firstWeights (n := n) (m := m) z i := fun _ => Nat.cast_nonneg _
  rw [supportGap, support_weighted _ hn, h.piece z p.1 _ hp, h.direction_apply,
    mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hv.support_eq i p, heights, mul_left_comm]

theorem comparison_iff (hv : RetainedData (h.vertices x) (h.atoms x)
    (fun i t => x (.width i t)) (h.heights x)) (ha : InCones Q (h.atoms x))
    (z : Sample (n + m) d) :
    ComparisonAt D x z ↔ Matches (fun i => retained (h.vertices x i))
      (coefficients x) (h.atoms x) (firstWeights z)
      (weightedSum B (fun i => (z.val (Fin.natAdd n i) : ℝ))) := by
  rw [ComparisonAt, Matches, h.volume z, sum_slots, ← Equiv.sum_comp h.slot]
  apply iff_of_eq
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [h.slot_weight, h.slot_face, h.mass, h.gap x hv ha z p]
  ring

theorem rows_iff :
    Rows.Holds x (compile D) ↔ InSimplex (coefficients x) ∧
      RetainedData (h.vertices x) (h.atoms x) (fun i t => x (.width i t)) (h.heights x) ∧
        InCones Q (h.atoms x) ∧ ∀ z : Sample (n + m) d,
          Matches (fun i => retained (h.vertices x i)) (coefficients x) (h.atoms x)
            (firstWeights z) (weightedSum B (fun i => (z.val (Fin.natAdd n i) : ℝ))) := by
  rw [compile_iff, h.conditions_iff]
  exact ⟨fun ⟨a, b, c, e⟩ => ⟨a, b, c, fun z => (h.comparison_iff x b c z).mp (e z)⟩,
    fun ⟨a, b, c, e⟩ => ⟨a, b, c, fun z => (h.comparison_iff x b c z).mpr (e z)⟩⟩

end ValidData

/-- Feasibility of the compiled rows with the input coefficients fixed. -/
def Solves (D : Data n m d k) (c : Coefficients n d) : Prop :=
  ∃ x : Column n d D.dim → ℝ, coefficients x = c ∧ Rows.Holds x (compile D)

/-- The compiled quadratic system defines the geometric comparison level. -/
theorem solves_iff {hs : 0 < s} (hB : Spanning (gridFan d hs) B)
    (h : ValidData (gridFan d hs) D B) (c : Coefficients n d) :
    Solves D c ↔ c ∈ level n d hs := by
  rw [retained_criterion hB]
  constructor
  · rintro ⟨x, rfl, hx⟩
    obtain ⟨hc, he⟩ := (h.rows_iff x).mp hx
    exact ⟨hc, h.vertices x, h.atoms x, _, h.heights x, he⟩
  · rintro ⟨hc, v, A, w, H, he⟩
    obtain ⟨x, hx, hv, ha, hw, hh⟩ := h.encode c v A w H
    refine ⟨x, hx, (h.rows_iff x).mpr ?_⟩
    rw [hx, hv, ha, hw, hh]
    exact ⟨hc, he⟩

end GridAlgorithm

end Papers.HeineShephard.Comparison

end

end
