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

public import Papers.HeineShephard.VolumePolynomial.HigherLiftSupport

/-!
# A reverse mixed-volume inequality for ternary cubics

Write `a,b,c,d,e,f` for the coefficients of `x³,x²y,x²z,xy²,xyz,y²z`.
For a volume polynomial on this support, the inequality is `a f ≤ c d`.
In mixed-volume notation it reads `|A| V(B,B,C) ≤ 3 V(A,A,C) V(A,B,B)`.

The proof uses the segment forced by the z-degree. If adding a segment
less than doubles the volume, its two endpoint translates overlap. The
body then contains a translate of the segment. This permits comparison
with the cylinder over the second summand.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set MvPolynomial
open scoped Pointwise

namespace Papers.HeineShephard.Lorentzian.Reverse

open VolumePolynomials

/-- Cubics of z-degree at most one and y-degree at most two,
in ordinary monomial coordinates. -/
def cubic (a b c d e f : ℝ) : MvPolynomial (Fin 3) ℝ :=
  C a * X 0 ^ 3 + C b * X 0 ^ 2 * X 1 + C c * X 0 ^ 2 * X 2 +
    C d * X 0 * X 1 ^ 2 + C e * X 0 * X 1 * X 2 + C f * X 1 ^ 2 * X 2

theorem homogeneous (a b c d e f : ℝ) : (cubic a b c d e f).IsHomogeneous 3 := by
  have x (i : Fin 3) := isHomogeneous_X ℝ i
  have h (r : ℝ) := isHomogeneous_C (σ := Fin 3) r
  exact ((((((h a).mul ((x 0).pow 3)).add
    (((h b).mul ((x 0).pow 2)).mul (x 1))).add
    (((h c).mul ((x 0).pow 2)).mul (x 2))).add
    (((h d).mul (x 0)).mul ((x 1).pow 2))).add
    ((((h e).mul (x 0)).mul (x 1)).mul (x 2))).add
    (((h f).mul ((x 1).pow 2)).mul (x 2))

private theorem fit_segment {n : ℕ} (A S : Body n)
    (h0 : (0 : Space n) ∈ S) (hS : affineDimension S = 1)
    (hvol : bodyVolume (A + S) < 2 * bodyVolume A) :
    ∃ p, translateBody p S ≤ A := by
  rw [HigherLift.affineDimension_eq_linearHull _ h0] at hS
  obtain ⟨u, v, hu, hv, he⟩ := exists_segment_of_finrank_linearHull_eq_one S hS
  have hsub {w : Space n} (hw : w ∈ S) :
      (translateBody w A : Set (Space n)) ⊆ (↑(A + S) : Set (Space n)) := by
    intro x hx
    exact Set.mem_add.mpr ⟨x - w, (mem_translateBody w A x).mp hx, w, hw, sub_add_cancel _ _⟩
  have hi : ¬ Disjoint (translateBody u A : Set (Space n)) (translateBody v A : Set (Space n)) := by
    intro hd
    have hm := measureReal_mono (union_subset (hsub hu) (hsub hv)) (bodyVolume_finite _)
    rw [measureReal_union hd (translateBody v A).isCompact.measurableSet
      (bodyVolume_finite _) (bodyVolume_finite _)] at hm
    change bodyVolume (translateBody u A) + bodyVolume (translateBody v A) ≤ _ at hm
    rw [bodyVolume_translate, bodyVolume_translate, ← two_mul] at hm
    exact hvol.not_ge hm
  obtain ⟨z, hz, hz'⟩ := Set.not_disjoint_iff.mp hi
  refine ⟨z - u - v, ?_⟩
  change (translateBody _ S : Set (Space n)) ⊆ _
  rw [coe_translateBody, he, vadd_segment]
  have h : z - u - v + u = z - v := by abel
  rw [vadd_eq_add, vadd_eq_add, h, sub_add_cancel]
  exact A.convex.segment_subset ((mem_translateBody v A z).mp hz') ((mem_translateBody u A z).mp hz)

private theorem leading {a b d : ℝ} (h : ∀ t : ℝ, 0 ≤ t → 0 ≤ a + b * t + d * t ^ 2) :
    0 ≤ d := by
  by_contra! hneg
  obtain ⟨t, ht⟩ := exists_gt (max 1 ((|a| + |b|) / -d))
  obtain ⟨ht1, htd⟩ := max_lt_iff.mp ht
  have ht0 := zero_lt_one.trans ht1
  have ha := mul_le_mul_of_nonneg_left ht1.le (abs_nonneg a)
  have hb := mul_le_mul_of_nonneg_right (le_abs_self b) ht0.le
  have hd := mul_lt_mul_of_pos_right ((div_lt_iff₀ (neg_pos.mpr hneg)).mp htd) ht0
  linarith only [h t ht0.le, ha, hb, hd, le_abs_self a]

private theorem cylinder (A B Z : Body 3) (hz : (0 : Space 3) ∈ Z) {a b c d f : ℝ}
    (h₁ : ∀ s : ℝ, 0 ≤ s → bodyVolume (A + s • Z) = a + c * s)
    (h₂ : ∀ t : ℝ, 0 ≤ t → bodyVolume (A + t • B) = a + b * t + d * t ^ 2)
    (h₃ : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → bodyVolume (t • B + s • Z) = f * t ^ 2 * s) :
    a * f ≤ c * d := by
  have he : bodyVolume A = a := by simpa [body_zero_smul] using h₁ 0 le_rfl
  have ha : 0 ≤ a := he ▸ bodyVolume_nonneg A
  have hc : 0 ≤ c := by
    have h : A ≤ A + Z := fun x hx => Set.mem_add.mpr ⟨x, hx, 0, hz, add_zero _⟩
    have hv := bodyVolume_mono h
    have hv' : bodyVolume (A + Z) = a + c := by simpa using h₁ 1 zero_le_one
    linarith
  have hd : 0 ≤ d := leading (a := a) (b := b) fun t ht =>
    (bodyVolume_nonneg _).trans_eq (h₂ t ht)
  by_contra! h
  have hap := (mul_nonneg hc hd).trans_lt h
  have hf := pos_of_mul_pos_right hap ha
  have ha' := pos_of_mul_pos_left hap hf.le
  let s := (a + d) / (c + f)
  have hs : 0 < s := by unfold s; positivity
  have hu : c * s < a := by
    unfold s
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  have hl : d < f * s := by
    unfold s
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
    linarith
  let S := s • Z
  have hS (t : ℝ) (ht : 0 ≤ t) : bodyVolume (t • S + B) = f * s * t := by
    rw [show S = s • Z from rfl, smul_smul, add_comm]
    simpa [mul_assoc, mul_comm, mul_left_comm] using h₃ 1 (t*s) zero_le_one (mul_nonneg ht hs.le)
  have hfull : 0 < bodyVolume (S + B) := by
    simpa using (show 0 < bodyVolume ((1 : ℝ) • S + B) by rw [hS _ zero_le_one]; positivity)
  have hdim := affineDimension_eq_of_growth S B (m := 1) (C := f*s) hfull
    (mul_pos hf hs) (fun t ht => by rw [hS t (zero_le_one.trans ht), pow_one]; simp)
  have h0 : (0 : Space 3) ∈ S := ⟨0, hz, smul_zero _⟩
  obtain ⟨p, hp⟩ := fit_segment A S h0 hdim (by
    change bodyVolume (A + s • Z) < _
    rw [h₁ _ hs.le, he]
    linarith)
  apply (sub_neg.mpr hl).not_ge
  apply leading (a := a) (b := b)
  intro t ht
  have hsub : translateBody p (t • B + S) ≤ A + t • B := by
    rw [translateBody, add_comm (t • B), ← add_assoc]
    exact Set.add_subset_add hp (Set.Subset.refl _)
  have hv := bodyVolume_mono hsub
  rw [bodyVolume_translate, h₂ _ ht, show S = s • Z from rfl, h₃ _ _ ht hs.le] at hv
  linarith

/-- The reverse mixed-volume inequality on this family, including vanishing
coefficients. The segment condition follows from the volume identities. -/
theorem reverse_mixed_volume {a b c d e f : ℝ}
    (h : coefficientsOfPolynomial (cubic a b c d e f) ∈ VolumeLocus 3 3) :
    a * f ≤ c * d := by
  obtain ⟨K, hK⟩ := h
  choose p hp using fun i => (K i).nonempty
  let L i := translateBody (-p i) (K i)
  have hL : Realizes L (coefficientsOfPolynomial (cubic a b c d e f)) := hK.translate _
  have hv (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
      bodyVolume (x • L 0 + y • L 1 + z • L 2) =
        a * x ^ 3 + b * x ^ 2 * y + c * x ^ 2 * z +
        d * x * y ^ 2 + e * x * y * z + f * y ^ 2 * z := by
    have he := hL ![x, y, z] (by intro i; fin_cases i <;> simp [hx, hy, hz])
    rw [evaluate_eq_polynomial_eval,
      coefficientPolynomial_coefficientsOfPolynomial _ (homogeneous _ _ _ _ _ _)] at he
    simpa [volumeFunction, weightedSum, Fin.sum_univ_three, cubic] using he.symm
  apply cylinder (L 0) (L 1) (L 2) (zero_mem_translateBody_neg (hp 2)) (b := b)
  · intro s hs
    simpa [body_zero_smul] using hv 1 0 s zero_le_one le_rfl hs
  · intro t ht
    simpa [body_zero_smul] using hv 1 t 0 zero_le_one ht le_rfl
  · intro t s ht hs
    simpa [body_zero_smul] using hv 0 t s le_rfl ht hs

end Papers.HeineShephard.Lorentzian.Reverse

end
end
