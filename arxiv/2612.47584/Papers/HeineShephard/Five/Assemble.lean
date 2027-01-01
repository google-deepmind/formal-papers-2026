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

public import Papers.HeineShephard.Five.DecodedComparison
public import Papers.HeineShephard.Five.FaceCodes

/-!
# Computing the actual auxiliary-variable levels of Theorem 2(i)

Starting from n, d and s, the construction enumerates faces, spanning
tests and finite substitutions. It emits the rows in the same sparse
format as the other quadratic comparison systems.
-/

@[expose] public section

open MeasureTheory Set Module
open scoped Pointwise
namespace Papers.HeineShephard.Comparison

open VolumePolynomials PolytopeGeometry

variable {d n m s : ℕ} {S : Set (Space d)}

namespace GridAlgorithm

open Approximation.Program

/-- Assemble the coefficient tables for a list of faces and a
family of integer substitutions. -/
def assemble (C : List (FaceCode d)) (U : Sample (n + m) d → Points d) :
    Data n m d C.length where
  dim i := (C.get i).j
  rows i := (C.get i).rows
  volume z := integerVolume (U z)
  mass z i := (C.get i).mass (U z)
  piece z i := (C.get i).piece (U z)

theorem assemble_valid {Q : Fan d} (B : Fin m → Body d) (C : List (FaceCode d))
    (U : Sample (n + m) d → Points d) (e : Q.Face ≃ Fin C.length)
    (he : ∀ F, (C.get (e F)).Represents F) (ht : Spanning Q B)
    (hv : ∀ z, (weightedSum B (fun i => (z.val (Fin.natAdd n i) : ℝ)) : Set (Space d)) =
      intHull (U z)) : Nonempty (ValidData Q (assemble (n := n) (m := m) C U) B) := by
  choose r hr hh using fun F => (he F).2.2
  have hc (z) : (integerVolume (U z) : ℝ) =
      bodyVolume (weightedSum B (fun i => (z.val (Fin.natAdd n i) : ℝ))) := by
    have hu := (weightedSum B (fun i => (z.val (Fin.natAdd n i) : ℝ))).nonempty
    rw [hv z] at hu
    have hn : U z ≠ [] := by
      intro hz
      simp [intHull, hz] at hu
    rw [integerVolume_correct hn]
    exact congrArg volume.real (hv z).symm
  have hp (z : Sample (n + m) d) : Q.IsTest
      (weightedSum B (fun i => (z.val (Fin.natAdd n i) : ℝ))) :=
    Fan.IsTest.weighted ht.test (fun _ => Nat.cast_nonneg _)
  exact ⟨⟨e, fun F => (he F).1, r, hr, fun F => (he F).2.1, hc,
    fun z F => (hh F _ _ (hp z) (hv z)).1, fun z F => (hh F _ _ (hp z) (hv z)).2⟩⟩

/-- All rational constants used at level s. The same face code is
retained at every substitution, fixing its projected volume unit. -/
def levelData (n d s : ℕ) : Data n (arrays d s).length d (faceList d s).length :=
  assemble (n := n) (m := (arrays d s).length) (faceList d s) (samplePoints (n := n) d s)

/-- The executable output of §5.3, a finite list of sparse rational
quadratic equations and inequalities for the specified n, d and s. -/
def system (n d s : ℕ) : Rows (Column n d (levelData n d s).dim) :=
  compile (levelData n d s)

theorem levelData_valid (n : ℕ) (hd : 0 < d) (hs : 0 < s) :
    Nonempty (ValidData (gridFan d hs) (levelData n d s) (testBody d s)) := by
  obtain ⟨e, he⟩ := faceList_correct (d := d) hs
  exact assemble_valid (n := n) (m := (arrays d s).length) (testBody d s)
    (faceList d s) (samplePoints (n := n) d s) e he (testBody_spanning hd hs)
    (sampleBody_eq (n := n) (d := d) (s := s))

/-- The arithmetic compiler computes precisely the comparison levels
defined by the normal fans of the grid zonotopes. -/
theorem system_correct (hd : 0 < d) (hs : 0 < s) (c : Coefficients n d) :
    c ∈ level n d hs ↔
      ∃ x, coefficients x = c ∧ Rows.Holds x (system n d s) := by
  obtain ⟨h⟩ := levelData_valid n hd hs
  exact (solves_iff (D := levelData n d s) (testBody_spanning hd hs) h c).symm

end GridAlgorithm

end Papers.HeineShephard.Comparison

end
