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

public import Papers.HeineShephard.Five.Assemble
public import Papers.HeineShephard.Five.CodeBounds
public import Papers.HeineShephard.Five.Counts
public import Papers.HeineShephard.Five.EntryHeight

/-!
# Polynomial size of the finite comparison criterion

The same bivariate polynomial works at every positive level and
for every arity in a given positive dimension. It bounds the
number of variables and constraints and the bit lengths of the data.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Module
open scoped Pointwise
namespace Papers.HeineShephard.Comparison

open VolumePolynomials PolytopeGeometry

variable {d n m s : ℕ} {S : Set (Space d)}

open MvPolynomial

/-- Arithmetic expression for the exponent in the coefficient bound. -/
def bitEstimate {R : Type} [CommSemiring R] (S : R) (d : ℕ) : R :=
  let D : R := d
  let H := (2 * (2 * S) + 1) ^ d * (2 * S)
  let J := (2 * H + 1) ^ d
  let N := J * D + J * D + (1 + J * (J * J))
  let M := J * (J * (D + 1))
  let b := D + ((N + 1 + (M + N + 1) * (H + 1 + 1) ^ 2) * N + 1)
  D * D + (↑(latticeDen d) + (1 + b) * D) + b + 2 * H + 4 * D ^ 2 + 1

/-- A single polynomial controlling the size parameters in §5.3. -/
def criterionPolynomial (d : ℕ) : MvPolynomial (Fin 2) ℕ :=
  let D : MvPolynomial (Fin 2) ℕ := d
  let H := (2 * (2 * X 1) + 1) ^ d * (2 * X 1)
  let J := (2 * H + 1) ^ d
  let A := J * D + J * D + (1 + J * (J * J))
  J ^ (d + 1) + A + (X 0 + A + 1) ^ d + countEstimate (X 0) (X 1) d +
    columnEstimate (X 0) (X 1) d + bitEstimate (X 1) d + 2

theorem criterionPolynomial_eval (d n s : ℕ) :
    eval ![n, s] (criterionPolynomial d) =
      ((2 * gridRadius d s + 1) ^ d) ^ (d + 1) + testCount d s + (n + testCount d s + 1) ^ d +
        countEstimate n s d + columnEstimate n s d + rowBits d s + 2 := by
  simp [criterionPolynomial, countEstimate, systemCount, columnEstimate, columnCount,
    bitEstimate, gridRadius, testCount,
    rowBits, gridBits, volumeBits, SummandRows.testBits, IntegralCone.bits]

open GridAlgorithm Approximation.Program

private theorem assemble_size {Q : Fan d} (hd : 0 < d) (C : List (FaceCode d))
    (U : Sample (n + m) d → Points d) (e : Q.Face ≃ Fin C.length)
    (he : ∀ F, (C.get (e F)).Represents F)
    (hr : ∀ i, ∀ x ∈ (C.get i).rows, ∃ v : LatticeBox d (2 * gridRadius d s),
      latticePoint v = latticeCast d x)
    (hb : ∀ F z, let b := d + gridBits d s
      Small (2 ^ volumeBits d b) (integerVolume (U z)) ∧
        Small (2 ^ volumeBits d b) ((C.get (e F)).mass (U z)) ∧
        ∃ v : LatticeBox d (2 ^ b), latticePoint v = latticeCast d ((C.get (e F)).piece (U z))) :
    SizeData (assemble (n := n) (m := m) C U) s := by
  refine ⟨?_, hr, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨F, rfl⟩ := e.surjective i
    exact (he F).1.le.trans F.j_le
  · let u : Normal d := ContinuousLinearMap.proj ⟨0, hd⟩
    have hu : u ≠ 0 := by
      intro h
      have hh := congrArg (fun f : Normal d => f (1 : Space d)) h
      exact one_ne_zero (show (1 : ℝ) = 0 from hh)
    exact fun z => (hb (Q.face u hu) z).1
  · intro z i
    obtain ⟨F, rfl⟩ := e.surjective i
    exact (hb F z).2.1
  · intro z i
    obtain ⟨F, rfl⟩ := e.surjective i
    exact (hb F z).2.2

theorem GridAlgorithm.levelData_size (n : ℕ) (hd : 0 < d) (hs : 0 < s) :
    SizeData (levelData n d s) s := by
  obtain ⟨e, he⟩ := faceList_correct (d := d) hs
  exact assemble_size (n := n) (m := (arrays d s).length) (s := s) hd
    (faceList d s) (samplePoints (n := n) d s) e he
    (fun i => (face_bounds _ (List.get_mem (faceList d s) i)).2)
    (fun F => sample_bounds (n := n) hd hs ((faceList d s).get (e F)) (he F))

/-- §5.3, quantitative finite presentation of the actual comparison levels.

The bound adds the cone, test and substitution counts, the number of scalar variables,
constraints and terms, and the maximum bit budget. Two bits cover equality
at a power of two and the sign. All rational coefficients of the expanded
rows are covered, independently of the values of the unknowns. -/
theorem polynomial_criterion (n : ℕ) (hd : 0 < d) (hs : 0 < s) :
    Fintype.card (gridFan d hs).Face + (arrays d s).length +
        Fintype.card (Sample (n + (arrays d s).length) d) +
        cost (GridAlgorithm.system n d s) + Fintype.card (Column n d (levelData n d s).dim) +
        rowBits d s + 2 ≤ eval ![n, s] (criterionPolynomial d) ∧
      SmallRows (2 ^ rowBits d s) (GridAlgorithm.system n d s) ∧
      ∀ c : Coefficients n d, c ∈ level n d hs ↔
        ∃ x, coefficients x = c ∧ Rows.Holds x (GridAlgorithm.system n d s) := by
  obtain ⟨h⟩ := levelData_valid n hd hs
  obtain ⟨hc, hv⟩ := cost_bound h (arrays_length d s)
    (fun i => (face_bounds _ (List.get_mem (faceList d s) i)).1)
  refine ⟨?_, (levelData_size n hd hs).height, system_correct hd hs⟩
  rw [criterionPolynomial_eval]
  have hh := Nat.add_le_add (face_count (grid_bound (d := d) hs)) (arrays_length d s)
  have ht := (sample_count (n + (arrays d s).length) d).trans (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.add_le_add_left (arrays_length d s) n) 1) d)
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hh ht) hc) hv) _) _

end Papers.HeineShephard.Comparison

end

end
