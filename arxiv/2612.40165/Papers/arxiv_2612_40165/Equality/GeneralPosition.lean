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

public import Papers.arxiv_2612_40165.Rigidity.GenericCertificates
public import Papers.arxiv_2612_40165.Rigidity.GenericNeighbors
public import Papers.arxiv_2612_40165.Rigidity.Stars

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Simultaneously generic white vectors and local pinning

The Gram determinants for all small tuples of white vertices and all
chosen pin sets can be multiplied with any existing nonzero polynomial
certificate. Thus the parameters retain the facet restriction property.
-/

open Module
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace Cubical

variable {W : Type*} {d : ℕ}

/-- Every tuple of at most `d` distinct white vertices has independent vectors. -/
def IndependentParameters (p : W → Fin d → ℝ) : Prop :=
  ∀ s : Finset W, s.card ≤ d → LinearIndependent ℝ (fun z : s => p z.val)

theorem IndependentParameters.on_tuple {p : W → Fin d → ℝ}
    (h : IndependentParameters p) {I : Type*} [Fintype I] (v : I → W)
    (hinj : Function.Injective v) (hcard : Fintype.card I ≤ d) :
    LinearIndependent ℝ (fun i => p (v i)) := by
  let s := Finset.univ.image v
  have hs : s.card ≤ d := by simpa [s, Finset.card_image_of_injective _ hinj] using hcard
  let f (i : I) : ↥s := ⟨v i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hfinj : Function.Injective f := fun _ _ he => hinj (congrArg Subtype.val he)
  exact (h s hs).comp f hfinj

/-- An orthogonality equation at each of `d` distinct white vertices
forces the vector to vanish. -/
theorem IndependentParameters.eq_zero {p : W → Fin d → ℝ}
    (h : IndependentParameters p) {I : Type*} [Fintype I] (v : I → W)
    (hinj : Function.Injective v) (hcard : Fintype.card I = d) (u : Fin d → ℝ)
    (hu : ∀ j, ∑ i, p (v j) i * u i = 0) : u = 0 := by
  let A : Matrix I (Fin d) ℝ := fun j => p (v j)
  have hi : LinearIndependent ℝ A.row := h.on_tuple v hinj hcard.le
  have hs : Function.Surjective A.mulVecLin := hi.mulVec_surjective
  have hd : finrank ℝ (Fin d → ℝ) = finrank ℝ (I → ℝ) := by simp [hcard]
  have hi' := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs
  apply hi'
  rw [map_zero]
  exact funext hu

/-- Add all small white tuples to any finite family of local polynomial
rank conditions. -/
theorem simultaneous_independent_parameters [Finite W]
    {J : Type*} [Finite J] {R C : J → Type*}
    [∀ j, Finite (R j)] [∀ j, Fintype (C j)]
    (A : ∀ j, Matrix (R j) (C j) (MvPolynomial (W × Fin d) ℝ))
    (hA : ∀ j, ∃ x : W × Fin d → ℝ, Function.Injective (evalMatrix (A j) x).mulVec) :
    ∃ Q : MvPolynomial (W × Fin d) ℝ, Q ≠ 0 ∧
      ∀ x : W × Fin d → ℝ, MvPolynomial.eval x Q ≠ 0 →
        (∀ j, Function.Injective (evalMatrix (A j) x).mulVec) ∧
        IndependentParameters (fun z i => x (z, i)) := by
  let K := {s : Finset W // s.card ≤ d}
  let localVectors (s : K) := neighborPolynomialMatrix d (fun w : s.val => w.val)
  have hV : ∀ s : K, ∃ x : W × Fin d → ℝ,
      Function.Injective (evalMatrix (localVectors s) x).mulVec := by
    intro s
    exact neighborMatrix_has_injective_specialization d (fun w : s.val => w.val)
      Subtype.val_injective (by simpa using s.property)
  obtain ⟨Q, hQ, h⟩ := simultaneous_injective_certificate_pair A localVectors hA hV
  refine ⟨Q, hQ, ?_⟩
  intro x hx
  obtain ⟨hr, hv⟩ := h x hx
  exact ⟨hr, fun s hs =>
    (neighborMatrix_injective_iff d (fun z : s => z.val) x).mp (hv ⟨s, hs⟩)⟩

namespace StarData

variable {B E N L T : Type*} {b : E → B} {w : E → W}

/-- Reuse a star's rows with a different set of pins. -/
def repin {I : Type*} (S : StarData b w N L T) (pin : I → N) :
    StarData b w N L I := { S with pin := pin }

end StarData
end Cubical

end
end Papers.arxiv_2612_40165
