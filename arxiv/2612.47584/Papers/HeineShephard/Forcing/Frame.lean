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

public import Papers.HeineShephard.Forcing.Transport

/-!
# A common coordinate frame for the four marked bodies

The normalisation keeps the original tuple and the common map in the
conclusion. This lets a further summand be transported along with the four
bodies which determine the frame.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

/-- Labels for the two planar bodies and the two marked segments. -/
abbrev Mark := Label Unit Unit

variable {D : Diagram Unit Unit ℝ} {K : Mark → K3}

theorem realizes_of_fits (h : D.Fits K) :
    Realizes (K ∘ coordinates) (cubic coordinates D.table) := by
  have he : bodyTable K = D.table := funext fun i => funext fun j => funext fun k => h i j k
  rw [← he]
  exact evaluate_bodyTable dim3 coordinates K

theorem centered_marks (hp : 0 < D.mix () ()) (hh : 0 < D.height ()) (h : D.Fits K) :
    ∃ L : Mark → K3, (∀ i, ∃ p, L i = translateBody p (K i)) ∧ (∀ i, (0 : P3) ∈ L i) ∧
      D.Fits L ∧ (∀ i, (∀ j, D.table i i j = 0) → ∃ a b : P3, L i = segmentBody a b) := by
  have hT := Diagram.symmetric (D := D) (fun _ _ => rfl)
  have hv : 0 < D.table (.B ()) (.B ()) (.C ()) := mul_pos hp hh
  choose p hp' using fun i => (K i).nonempty
  let L : Mark → K3 := fun i => translateBody (-(p i)) (K i)
  have hL : Realizes (L ∘ coordinates) (cubic coordinates D.table) :=
    (realizes_of_fits h).translate (fun i => -p (coordinates i))
  have h₀ (i : Mark) : (0 : P3) ∈ L i := zero_mem_translateBody_neg (hp' i)
  refine ⟨L, fun i => ⟨_, rfl⟩, h₀, ?_, ?_⟩
  · intro i j k
    unfold L
    rw [triple_translations, h]
  intro z hz
  have hfull := cubic_full coordinates hT hL hv
  obtain ⟨α, hα, he, -⟩ := degree_dimension hL hfull {coordinates.symm z}
  have hsf := cubic_squarefree (u := coordinates) hT hz α hα.ne'
  simp only [partialExponent, partialBodySum, Finset.sum_singleton, Function.comp_apply,
    Equiv.apply_symm_apply, HigherLift.affineDimension_eq_linearHull _ (h₀ _)] at he
  obtain ⟨a, b, -, -, hab⟩ := exists_segment_of_finrank_linearHull_le_one _ (h₀ z) (he ▸ hsf)
  exact ⟨a, b, body_eq_segmentBody hab⟩

theorem scaled_marks (hp : 0 < D.mix () ()) (hh : 0 < D.height ()) (h : D.Fits K) :
    ∃ (T : P3 →L[ℝ] P3) (J : ℝ), 0 < J ∧ ∃ (B C : Unit → K2) (w : Unit → P3) (v : P3),
      Transport T K (layout B C w v) ∧ ∀ i j k,
        J * triple (layout B C w v i) (layout B C w v j) (layout B C w v k) =
          D.table i j k := by
  obtain ⟨X, hX, h₀, hT, hs⟩ := centered_marks hp hh h
  have hv : 0 < D.table (.B ()) (.B ()) (.C ()) := mul_pos hp hh
  have hB (i j k : Unit) : triple (X (.B i)) (X (.B j)) (X (.B k)) = 0 :=
    hT _ _ _
  have hC (i j k : Unit) : triple (X (.C i)) (X (.C j)) (X (.C k)) = 0 :=
    hT _ _ _
  have hBC : 0 < triple (X (.B ())) (X (.B ())) (X (.C ())) := by rw [hT]; exact hv
  obtain ⟨T,hTB,hTC⟩ := group_frame (B := fun i => X (.B i)) (C := fun i => X (.C i))
    (fun _ => h₀ _) (fun _ => h₀ _) hB hC hBC
  let L := fun i => mapBody T.toContinuousLinearMap (X i)
  have hb (i : Unit) : ∃ B, L (.B i) = Bplane B := by
    apply Bplane_of_range
    rintro _ ⟨x,hx,rfl⟩
    exact hTB _ _ hx
  have hc (i : Unit) : ∃ C, L (.C i) = Cplane C := by
    apply Cplane_of_range
    rintro _ ⟨x,hx,rfl⟩
    exact hTC _ _ hx
  have href (i : Mark) (hi : ∀ j, D.table i i j = 0) :
      ∃ v p, L i = translateBody p (spoke v) := by
    obtain ⟨a,b,he⟩ := hs i hi
    refine ⟨T b - T a,T a,?_⟩
    rw [show L i = mapBody T.toContinuousLinearMap (X i) from rfl, he, map_segmentBody]
    exact spoke_origin _ _
  choose B hB' using hb
  choose C hC' using hc
  choose w p hS' using fun a => href (.S a) (D.repeated_S a)
  obtain ⟨v,q,hI'⟩ := href .I D.repeated_I
  have he (i : Mark) : ∃ x, L i = translateBody x (layout B C w v i) := by
    cases i with
    | B i => exact ⟨0, by rw [translateBody_zero]; exact hB' i⟩
    | C i => exact ⟨0, by rw [translateBody_zero]; exact hC' i⟩
    | S a => exact ⟨p a,hS' a⟩
    | I => exact ⟨q,hI'⟩
  have ht : Transport T.toContinuousLinearMap K L := by
    intro i
    obtain ⟨u, hu⟩ := hX i
    exact ⟨T u, by unfold L; rw [hu, mapBody_translate]; rfl⟩
  refine ⟨_, LinearFrame.volumeFactor T, ?_, B, C, w, v, ht.translate he, ?_⟩
  · exact_mod_cast LinearFrame.volumeFactor_pos T
  intro i j k
  rw [← triple_of_translated he]
  exact (triple_frame dim3 T _ _ _).symm.trans (hT i j k)

theorem central_marks (hp : 0 < D.mix () ()) (hh : 0 < D.height ()) (h : D.Fits K) :
    ∃ (T : P3 →L[ℝ] P3) (B C : Unit → K2) (w : Unit → P3),
      Transport T K (layout B C w (refVec 0 1)) ∧ D.Fits (layout B C w (refVec 0 1)) := by
  obtain ⟨U, J, hJ, B, C, w, v, hu, hv⟩ := scaled_marks hp hh h
  have hB : J * triple (Bplane (B ())) (Bplane (B ())) (spoke v) = D.mix () () :=
    hv (.B ()) (.B ()) .I
  have hC : J * triple (Cplane (C ())) (Cplane (C ())) (spoke v) = D.mix () () :=
    hv (.C ()) (.C ()) .I
  have h₁ : v 1 ≠ 0 := by
    intro hz
    rw [triple_BBs,hz,abs_zero,zero_mul,mul_zero] at hB
    exact hp.ne hB
  have h₂ : v 2 ≠ 0 := by
    intro hz
    rw [triple_CCs,hz,abs_zero,zero_mul,mul_zero] at hC
    exact hp.ne hC
  obtain ⟨T,hT,hT₁,hT₂,hvol⟩ := adjust_central h₁ h₂ hJ
  obtain ⟨B',C',hx⟩ := layout_map B C w v T hT₁ hT₂
  rw [hT] at hx
  refine ⟨_, B', C', T ∘ w, hu.map hx, ?_⟩
  intro i j k
  rw [← hx, ← hx, ← hx, hvol, hv]

theorem normalized_marks (hp : 0 < D.mix () ()) (hh : 0 < D.height ()) (h : D.Fits K) :
    ∃ (T : P3 →L[ℝ] P3) (B C : Unit → K2) (a b : Unit → ℝ),
      Transport T K (place B C a b) ∧ D.Fits (place B C a b) ∧ ∀ l, |b l| = D.q := by
  obtain ⟨T, B, C, w, ht, hf⟩ := central_marks hp hh h
  have hB : triple (Bplane (B ())) (Bplane (B ())) (ref 0 1) = D.mix () () :=
    hf (.B ()) (.B ()) .I
  have hC : triple (Cplane (C ())) (Cplane (C ())) (ref 0 1) = D.mix () () :=
    hf (.C ()) (.C ()) .I
  rw [triple_BBr,abs_one,one_mul] at hB
  rw [triple_CCr] at hC
  have h₁ (l : Unit) : |w l 1| = D.q := by
    have hx : triple (Bplane (B ())) (Bplane (B ())) (spoke (w l)) = D.q * D.mix () () :=
      hf (.B ()) (.B ()) (.S l)
    rw [triple_BBs, hB] at hx
    exact mul_right_cancel₀ hp.ne' hx
  have h₂ (l : Unit) : |w l 2| = 1 := by
    have hx : triple (Cplane (C ())) (Cplane (C ())) (spoke (w l)) = D.mix () () :=
      hf (.C ()) (.C ()) (.S l)
    rw [triple_CCs, hC] at hx
    exact mul_right_cancel₀ hp.ne' (hx.trans (one_mul _).symm)
  choose a b p h' using fun l => spoke_upward (h₂ l)
  have he (i : Mark) :
      ∃ x, layout B C w (refVec 0 1) i = translateBody x (place B C a b i) := by
    cases i with
    | B i => exact ⟨0,(translateBody_zero _).symm⟩
    | C i => exact ⟨0,(translateBody_zero _).symm⟩
    | S l => exact ⟨p l,(h' l).1⟩
    | I => exact ⟨0,(translateBody_zero _).symm⟩
  exact ⟨T, B, C, a, b, ht.translate he,
    fun i j k => (triple_of_translated he i j k).symm.trans (hf i j k),
    fun l => (h' l).2.trans (h₁ l)⟩

end Papers.HeineShephard.Arithmetic.Forcing
