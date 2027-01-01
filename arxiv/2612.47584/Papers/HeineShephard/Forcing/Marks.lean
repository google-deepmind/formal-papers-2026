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

public import Papers.HeineShephard.Forcing.Frame
public import Papers.HeineShephard.Forcing.Rectangles

/-!
# Putting both planar copies and both segments in standard position
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

/-- The order b, c, s, i in the printed cubic. -/
def marked (Z : K2) (t q : ℝ) : Mark → K3 :=
  place (fun _ => Z) (fun _ => Z) (fun _ => t) (fun _ => q)

variable {D : Diagram Unit Unit ℝ} {K : Mark → K3}

theorem standardize (hp : 0 < D.mix () ()) (hh : 0 < D.height ()) (h : D.Fits K)
    {T : P3 →L[ℝ] P3} {B C : Unit → K2} {a b : Unit → ℝ}
    (ht : Transport T K (place B C a b)) (hf : D.Fits (place B C a b))
    {r : ℝ} (s t q : ℝ) (hr : |r| = 1) (ha : r * a () + s * (b () - 1) = t)
    (hb : b () = q) :
    ∃ Z : K2, Equivalent K (marked Z t q) ∧ D.Fits (marked Z t q) := by
  let U := adjust r s s 1 1
  have h₁ (x : P3) (hx : x 1 = 0) : U x 1 = 0 := by simp [U, adjust_apply, hx]
  have h₂ (x : P3) (hx : x 2 = 0) : U x 2 = 0 := by simp [U, adjust_apply, hx]
  obtain ⟨B', C', he⟩ :=
    layout_map B C (fun i => refVec (a i) (b i)) (refVec 0 1) U h₁ h₂
  let L : Mark → K3 := place B' C' (fun _ => t) (fun _ => q)
  have he' (i : Mark) : mapBody U (place B C a b i) = L i := by
    unfold L
    rw [← layout_place, ← layout_place, he]
    have hw : U ∘ (fun i => refVec (a i) (b i)) = fun _ => refVec t q := by
      funext i
      cases i
      rw [Function.comp_apply, show U = adjust r s s 1 1 from rfl, adjust_ref, ha, hb]
    rw [hw]
    simp only [U, adjust_ref, sub_self, mul_zero, add_zero]
  have hg : D.Fits L := by
    intro i j k
    rw [← he', ← he', ← he']
    simp only [U, triple_adjust, mul_one, hr, one_mul, hf i j k]
  have h' : D.Fits (place B' C' (fun _ => t) (fun _ => q)) := hg
  have heq (i : Mark) : ∃ v, L i = translateBody v (marked (B' ()) t q i) := by
    cases i with
    | C i =>
      cases i
      obtain ⟨x, hx⟩ := h'.same hp ()
      refine ⟨Holonomy.embedXY x, ?_⟩
      simp only [L, marked, place, Cplane, hx, mapBody_translate]
    | B i => cases i; exact ⟨0, (translateBody_zero _).symm⟩
    | S _ => exact ⟨0, (translateBody_zero _).symm⟩
    | I => exact ⟨0, (translateBody_zero _).symm⟩
  have hu := (ht.map he').translate heq
  have hg' : D.Fits (marked (B' ()) t q) :=
    fun i j k => (triple_of_translated heq i j k).symm.trans (hg i j k)
  have hpos : 0 < triple (K (.B ())) (K (.B ())) (K (.C ())) := by
    rw [h]
    exact mul_pos hp hh
  exact ⟨_, ⟨_, hu.det_eq_one hpos (by rw [h, hg']), hu⟩, hg'⟩

theorem standard_shear {A V : ℝ} (hA : 0 < A) (hV : 1 / 2 < V)
    (h : (diagram A V).Fits K) :
    ∃ Z : K2, Equivalent K (marked Z 1 1) ∧ ht Z = 1 ∧ area Z = A ∧ mixed Z = V := by
  have hp : 0 < (diagram A V).mix () () := mul_pos (by norm_num) hA
  obtain ⟨T, B, C, a, b, ht, hf, hb⟩ := normalized_marks hp zero_lt_one h
  obtain ⟨rfl, ha⟩ := orientation hA hV hf hb
  obtain ⟨Z, hz, h'⟩ := standardize hp zero_lt_one h ht hf 0 1 1 ha (by
    have hx := congrArg (fun x : ℝ => x ^ 2) ha
    simpa [sq_abs, ← pow_two] using hx) rfl
  exact ⟨Z, hz, (data_iff A V Z).mp (Diagram.Fits.data h' hp)⟩

theorem shear_section {A V : ℝ} (hA : 0 < A) (hV : 1 / 2 < V) :
    H A V ∈ VolumeLocus 4 3 ↔
      ∃ Z : K2, ht Z = 1 ∧ area Z = A ∧ mixed Z = V := by
  constructor
  · rintro ⟨K, hK⟩
    have hf : (diagram A V).Fits (K ∘ coordinates.symm) :=
      cubic_recovers coordinates (Diagram.symmetric (fun _ _ => rfl)) hK
    obtain ⟨Z, _, hz⟩ := standard_shear hA hV hf
    exact ⟨Z, hz⟩
  rintro ⟨Z, hZ⟩
  exact Diagram.data_locus coordinates (D := diagram A V) le_rfl ((data_iff A V Z).mpr hZ)

end Papers.HeineShephard.Arithmetic.Forcing
