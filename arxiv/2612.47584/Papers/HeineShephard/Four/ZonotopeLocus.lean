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

public import Papers.HeineShephard.Four.CutWitness
public import Papers.HeineShephard.Four.LocalObstruction
public import Papers.HeineShephard.VolumePolynomial.ExtraVariables

/-!
# The cubic obstruction for zonotopes and zonoids

Any class of bodies containing the zonotopes inherits the lower bound.
The upper bound uses all convex bodies. We use PaperLib's affine convention
for both classes, and also exhibit centred zonoid realizations.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.SectionFour

open Filter PlanarInteraction PlanarExtrusion PlanarEdges OAI.Paper092
open scoped Topology

/-- Cubics realized by tuples from the specified class of convex bodies. -/
def restrictedLocus (P : Body 3 → Prop) (n : ℕ) : Set (Coefficients n 3) :=
  {c | ∃ K : Fin n → Body 3, Realizes K c ∧ ∀ i, P (K i)}

/-- Increments feasible in the specified class. -/
def restrictedIncrements (P : Body 3 → Prop) (R ε : ℝ) : Set ℝ :=
  {w | 0 ≤ w ∧ ∃ b, 1 - ε ≤ b ∧ family R (R + w) b ∈ restrictedLocus P 3}

private theorem map_zonotope {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ConvexBody E} (h : K.IsZonotope)
    (T : E →L[ℝ] F) : (mapBody T K).IsZonotope := by
  have he : mapBody T K = K.map T := by
    apply ConvexBody.ext
    rw [coe_mapBody, ConvexBody.coe_map]
  rw [he]
  exact h.map T

private theorem tuple_zonotope {A B : ConvexBody Plane} (ha : A.IsZonotope)
    (hb : B.IsZonotope) (r : ℝ) (i : Fin 3) : (r • cubicTuple A B B i).IsZonotope := by
  apply ConvexBody.IsZonotope.smul
  apply map_zonotope
  fin_cases i
  · exact map_zonotope ha embedXY
  · exact map_zonotope hb embedYZ
  · exact map_zonotope hb embedXZ

variable {R ε : ℝ} {P : Body 3 → Prop}

theorem zonotope_witness (hR : 1 < R) (he : 0 < ε) (hs : ε ≤ 1 / 16) :
    ∃ w b : ℝ, 0 ≤ w ∧ 1 - ε ≤ b ∧ lowerConstant * ε ^ 2 * Real.log (1 / ε) ≤ w ∧
      family R (R + w) b ∈ restrictedLocus ConvexBody.IsZonotope 3 ∧
      ZonoidRealizable (family R (R + w) b) := by
  obtain ⟨hb, hw, A, B, r, _, hreal, _, h⟩ := geometric_witness hR he hs true
  obtain ⟨hz, hz', hZ⟩ := h rfl
  have hl := Real.log_pos (one_lt_div he |>.mpr (show ε < 1 by linarith))
  exact ⟨_, _, (mul_nonneg (mul_nonneg lowerConstant_pos.le (sq_nonneg _)) hl.le).trans hw,
    hb, hw, ⟨_, hreal, tuple_zonotope hz hz' r⟩, hZ⟩

/-- The order in (4.2) is unchanged for the indicated class. -/
theorem restricted_bounds (hR : 1 < R) (hP : ∀ K, K.IsZonotope → P K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (restrictedIncrements P R ε).Nonempty ∧ BddAbove (restrictedIncrements P R ε) ∧
      lowerConstant * ε ^ 2 * Real.log (1 / ε) ≤ sSup (restrictedIncrements P R ε) ∧
      sSup (restrictedIncrements P R ε) ≤ C * ε ^ 2 * Real.log (1 / ε) := by
  obtain ⟨_, C, δ, _, hc, hδ, h⟩ := logarithmic_bounds hR
  refine ⟨C, hc, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))]
    with ε he hsmall hs
  obtain ⟨w, b, hw, hb, hlow, ⟨K, hK, hz⟩, _⟩ := zonotope_witness hR he (le_of_lt hs)
  have hm : w ∈ restrictedIncrements P R ε :=
    ⟨hw, b, hb, K, hK, fun i => hP _ (hz i)⟩
  have hn := Set.nonempty_of_mem hm
  have hsub : restrictedIncrements P R ε ⊆ increments 0 R ε := by
    rintro u ⟨hu, b', hb', L, hL, _⟩
    exact ⟨hu, b', hb', by rw [lifted_zero]; exact ⟨L, hL⟩⟩
  obtain ⟨_, hbd, _, hsup⟩ := h ε he hsmall 0
  exact ⟨hn, hbd.mono hsub, hlow.trans (le_csSup (hbd.mono hsub) hm),
    (csSup_le_csSup hbd hn hsub).trans hsup⟩

private theorem obstruction (k : ℕ) (hP : ∀ K, K.IsZonotope → P K) (hR : 1 < R) :
    ¬ SemialgebraicAt (extraVariables k ⁻¹' restrictedLocus P (3 + k)) (family R R 1) := by
  rw [← lifted_zero]
  refine local_obstruction (k := 0) (S := extraVariables k ⁻¹' restrictedLocus P (3 + k))
    hR ?_ lowerConstant_pos ?_
  swap
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))]
      with ε he hs
    obtain ⟨w, b, hw, hb, hlow, ⟨K, hK, hz⟩, _⟩ := zonotope_witness hR he (le_of_lt hs)
    refine ⟨w, b, hw, hb, ?_, hlow⟩
    rw [lifted_zero]
    refine ⟨extraPointBodies k K, hK.extraPointBodies k, fun i => hP _ ?_⟩
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa only [extraPointBodies, Fin.addCases_left] using hz j
    · intro j
      simpa only [extraPointBodies, Fin.addCases_right] using
        (ConvexBody.isZonotope_zero : (0 : Body 3).IsZonotope)
  · rintro c ⟨K, hK, _⟩
    exact (extraVariables_mem_iff (k := k) c).mp ⟨K, hK⟩

theorem not_semialgebraic_restricted {n : ℕ} (hn : 3 ≤ n)
    (hP : ∀ K, K.IsZonotope → P K) :
    ¬ TauCeti.IsSemialgebraic (restrictedLocus P n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  intro h
  have hs := h.preimage_eval (extraVariableCoordinate (m := 3) (d := 3) k)
  have he : (fun c β => MvPolynomial.eval c (extraVariableCoordinate k β)) =
      (extraVariables k : Coefficients 3 3 → Coefficients (3 + k) 3) :=
    funext fun c => funext (extraVariableCoordinate_eval k c)
  rw [he] at hs
  exact obstruction k hP (by norm_num : (1 : ℝ) < 2)
    ⟨_, hs, Eventually.of_forall fun _ => Iff.rfl⟩

/-- The two conclusions at the end of §4. -/
theorem zonotopes_and_zonoids {n : ℕ} (hn : 3 ≤ n) :
    ¬ TauCeti.IsSemialgebraic (restrictedLocus ConvexBody.IsZonotope n) ∧
    ¬ TauCeti.IsSemialgebraic (restrictedLocus ConvexBody.IsAffineZonoid n) :=
  ⟨not_semialgebraic_restricted hn (fun _ h => h),
    not_semialgebraic_restricted hn (fun _ h => h.isAffineZonoid)⟩

end VolumePolynomials.SectionFour

end

end

end Papers.HeineShephard
