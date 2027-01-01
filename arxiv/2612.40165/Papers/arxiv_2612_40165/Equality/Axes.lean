/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.Geometry.FaceIncidence
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Coordinates from supporting functionals

At a corner, the `i`-th neighbour is the only one off the `i`-th
supporting hyperplane. This diagonal evaluation matrix gives a lower
bound on the dimension. At equality it also expresses every displacement
in the directions of the neighbours.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n k : ℕ}

/-- An affine base point, `k` further points and functionals separating
them one at a time. -/
structure AxisData (S : Set (E n)) (x : E n) (a : Fin k → E n) where
  /-- The origin of the edge directions lies in the set. -/
  base : x ∈ S
  /-- All endpoints lie in the same set. -/
  mem : ∀ i, a i ∈ S
  /-- Functionals that distinguish the edge directions. -/
  form : Fin k → E n →L[ℝ] ℝ
  /-- Each functional is positive along its own difference vector. -/
  pos : ∀ i, 0 < form i (x - a i)
  /-- Each functional vanishes on the other difference vectors. -/
  off : ∀ i j, i ≠ j → form i (x - a j) = 0

namespace AxisData

variable {S : Set (E n)} {x : E n} {a : Fin k → E n} (A : AxisData S x a)

/-- The coordinate readings on a displacement vector. -/
def readings : vectorSpan ℝ S →ₗ[ℝ] (Fin k → ℝ) :=
  LinearMap.pi fun i => (A.form i).toLinearMap.comp (vectorSpan ℝ S).subtype

/-- An edge direction in the linear span of differences. -/
def step (i : Fin k) : vectorSpan ℝ S :=
  ⟨x - a i, vsub_mem_vectorSpan ℝ A.base (A.mem i)⟩

/-- Form the linear combination of the chosen edge directions with coefficients r. -/
def expand (r : Fin k → ℝ) : vectorSpan ℝ S :=
  ∑ i, (r i / A.form i (x - a i)) • A.step i

theorem readings_expand (r : Fin k → ℝ) : A.readings (A.expand r) = r := by
  ext i
  change A.form i (A.expand r).val = r i
  rw [expand, Submodule.coe_sum, map_sum, Finset.sum_eq_single i]
  · change A.form i ((r i / A.form i (x - a i)) • (x - a i)) = r i
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (A.pos i).ne']
  · intro j _ hji
    change A.form i ((r j / A.form j (x - a j)) • (x - a j)) = 0
    rw [map_smul, A.off i j hji.symm, smul_zero]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

theorem surjective : Function.Surjective A.readings := fun r => ⟨_, A.readings_expand r⟩

include A in
theorem dim_lower : k ≤ faceDim S := by
  have h := LinearMap.finrank_le_finrank_of_surjective A.surjective
  rw [Module.finrank_pi, Fintype.card_fin] at h
  exact h

theorem coordinates (hd : faceDim S = k) {y : E n} (hy : y ∈ S) :
    x - y = ∑ i, (A.form i (x - y) / A.form i (x - a i)) • (x - a i) := by
  have hdim : Module.finrank ℝ (vectorSpan ℝ S) = Module.finrank ℝ (Fin k → ℝ) := by
    rw [Module.finrank_pi, Fintype.card_fin]
    exact hd
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr A.surjective
  let z : vectorSpan ℝ S := ⟨x - y, vsub_mem_vectorSpan ℝ A.base hy⟩
  have h := congrArg Subtype.val (hi (A.readings_expand (A.readings z))).symm
  rw [expand, Submodule.coe_sum] at h
  exact h

theorem evaluate (hd : faceDim S = k) {y : E n} (hy : y ∈ S) (f : E n →L[ℝ] ℝ) :
    f x - f y = ∑ i, (A.form i (x - y) / A.form i (x - a i)) * (f x - f (a i)) := by
  conv_lhs => rw [← map_sub, A.coordinates hd hy, map_sum]
  simp only [map_smul, smul_eq_mul, map_sub]

end AxisData
end PolytopeGeometry

end
end Papers.arxiv_2612_40165
