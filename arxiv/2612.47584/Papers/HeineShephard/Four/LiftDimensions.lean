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

public import Papers.HeineShephard.Four.LiftCone
public import Papers.HeineShephard.VolumePolynomial.HigherLiftFrame

/-!
# Subspaces forced by a lifted polynomial

The two degree bounds follow from the growth estimate behind Lemma 2.2.
Only the value at the all-ones tuple of the remaining weights is needed.
A separate argument treats a total sum of volume zero.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.QuadraticLift

open HigherLift

variable {n d k : ℕ} {G H J : (Fin n → ℝ) → ℝ}

/-- Identification on the positive half-line avoids cancelling a power at the origin. -/
theorem compare_quadratics {a b c g h j : ℝ}
    (he : ∀ x : ℝ, 0 < x → a + x * b + x ^ 2 * c = g + x * h + x ^ 2 * j) :
    a = g ∧ b = h ∧ c = j := by
  have h₁ := he 1 (by norm_num)
  have h₂ := he 2 (by norm_num)
  have h₃ := he 3 (by norm_num)
  constructor
  · linarith
  constructor <;> linarith

theorem centered {f : ℝ → (Fin n → ℝ) → ℝ} (h : Represented d f) :
    ∃ (K : Body d) (L : Fin n → Body d),
      (0 : Space d) ∈ K ∧ (∀ i, (0 : Space d) ∈ L i) ∧
        ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) → ∀ x : ℝ, 0 ≤ x →
          bodyVolume (x • K + weightedSum L t) = f x t := by
  obtain ⟨K, L, hL⟩ := h
  obtain ⟨p, hp⟩ := K.nonempty
  choose v hv using fun i => (L i).nonempty
  refine ⟨translateBody (-p) K, fun i => translateBody (-v i) (L i),
    zero_mem_translateBody_neg hp, fun i => zero_mem_translateBody_neg (hv i), ?_⟩
  intro t ht x hx
  have he : x • translateBody (-p) K = translateBody (x • -p) (x • K) := by
    rw [translateBody, smul_add, ← pointBody_smul]
    rfl
  rw [he, weightedSum_translate L (fun i => -v i), translateBody_add, bodyVolume_translate,
    hL _ ht _ hx]

theorem of_null_total (hd : 0 < d) (K : Body (d + k)) (L : Fin n → Body (d + k))
    (h : ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) → ∀ x : ℝ, 0 ≤ x →
      bodyVolume (x • K + weightedSum L t) = lifted k G H J x t)
    (hz : bodyVolume (K + ∑ i, L i) = 0) :
    Represented d (fun x t => G t + x * H t + x ^ 2 * J t) := by
  obtain ⟨A, hA⟩ := zero_mem_volumeLocus (n := n + 1) hd
  refine ⟨A 0, fun i => A i.succ, ?_⟩
  intro t ht x hx
  have hall (z : ℝ) (hz' : 0 ≤ z) : ∀ i, 0 ≤ (Fin.cons z t : Fin (n + 1) → ℝ) i := by
    intro i
    cases i using Fin.cases with
    | zero => exact hz'
    | succ i => exact ht i
  have he (z : ℝ) (hz' : 0 < z) :
      G t + z * H t + z ^ 2 * (correction k * J t) = 0 + z * 0 + z ^ 2 * 0 := by
    let u : Fin (n + 1) → ℝ := Fin.cons z t
    have hu := hall z hz'.le
    have hv := volumeFunction_le (Fin.cons K L : Fin (n + 1) → Body (d + k)) u hu
      (show 0 ≤ ∑ i, u i from Finset.sum_nonneg fun i _ => hu i)
      (fun i => Finset.single_le_sum (fun j _ => hu j) (Finset.mem_univ i))
    simp only [volumeFunction, weightedSum, u, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      hz, mul_zero] at hv
    have hzero := le_antisymm hv (bodyVolume_nonneg _)
    change bodyVolume (z • K + weightedSum L t) = 0 at hzero
    rw [h _ ht _ hz'.le, lifted] at hzero
    have hq := (mul_eq_zero.mp hzero).resolve_left (pow_pos hz' k).ne'
    linarith
  obtain ⟨hG, hH, hc⟩ := compare_quadratics he
  have hJ := (mul_eq_zero.mp hc).resolve_left (correction_pos k).ne'
  have ha := hA _ (hall x hx)
  simp only [volumeFunction, weightedSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    evaluate, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at ha
  simpa only [weightedSum, hG, hH, hJ, mul_zero, add_zero] using ha.symm

private theorem upper_from_growth {K L : Body d} {m : ℕ} (hK : (0 : Space d) ∈ K)
    (hL : (0 : Space d) ∈ L) (hp : 0 < bodyVolume (K + L))
    {C : ℝ} (he : ∀ x : ℝ, 1 ≤ x → bodyVolume (x • K + L) ≤ C * x ^ m) :
    finrank ℝ (linearHull K) ≤ m := by
  obtain ⟨c, _, hc, _, hv⟩ := centered_volume_growth K L hK hL hp
  exact exponent_le_of_growth_bound hc (fun x hx => (hv x hx).1.trans (he x hx))

theorem dimension_bounds (K L : Body (d + k)) (hK : (0 : Space (d + k)) ∈ K)
    (hL : (0 : Space (d + k)) ∈ L) (hp : 0 < bodyVolume (K + L))
    {g h j : ℝ} (he : ∀ x : ℝ, 0 ≤ x →
      bodyVolume (x • K + L) = x ^ k * (g + x * h + j * x ^ 2)) :
    finrank ℝ (linearHull K) ≤ k + 2 ∧ finrank ℝ (linearHull L) ≤ d := by
  constructor
  · apply upper_from_growth hK hL hp (C := |g| + |h| + |j|)
    intro x hx
    have hpos := zero_lt_one.trans_le hx
    have hg : g ≤ |g| * x ^ 2 :=
      (le_abs_self g).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hx))
    have hh : x * h ≤ |h| * x ^ 2 := by
      rw [mul_comm x]
      exact mul_le_mul (le_abs_self h) (by nlinarith) hpos.le (abs_nonneg _)
    have hj := mul_le_mul_of_nonneg_right (le_abs_self j) (sq_nonneg x)
    rw [he x hpos.le, pow_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hpos.le k)
  · apply upper_from_growth hL hK (add_comm K L ▸ hp) (C := |g| + |h| + |j|)
    intro x hx
    have hx' := zero_lt_one.trans_le hx
    have hv : x • L + K = x • (x⁻¹ • K + L) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hx'.ne', one_smul, add_comm (x • L) K]
    have hi := inv_pos.mpr hx'
    have hle : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
    have hh : x⁻¹ * h ≤ |h| := (mul_le_mul_of_nonneg_left (le_abs_self _) hi.le).trans
      (mul_le_of_le_one_left (abs_nonneg h) hle)
    have hj : j * (x⁻¹) ^ 2 ≤ |j| :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (by nlinarith))
    rw [hv, bodyVolume_smul _ hx'.le, he _ hi.le, pow_add, inv_pow, mul_assoc,
      ← mul_assoc (x ^ k), mul_inv_cancel₀ (pow_pos hx' k).ne', one_mul,
      mul_comm (|g| + |h| + |j|)]
    exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self g]) (pow_nonneg hx'.le d)

end VolumePolynomials.QuadraticLift

end

end

end Papers.HeineShephard
