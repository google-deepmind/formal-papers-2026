/-
Copyright (c) 2026 the Omega Institute and Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.PinchingOrbitIntegral
public import Papers.arxiv_2611_30220.PinchingOrbitRatios
public import Papers.arxiv_2611_30220.PinchingRigidity

/-!
# Equality for pure decompositions in coordinate blocks

Ported from the Lean companion to arXiv:2611.30220v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Pinching

open Matrix Representations
open scoped BigOperators ComplexOrder MatrixOrder

variable {X B I : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] [Fintype I]

private theorem coherent_coords (v : X × B → ℂ) (h : 0 < gain (projector v)) :
    ∃ i j : X × B, i.1 ≠ j.1 ∧ v i ≠ 0 ∧ v j ≠ 0 := by
  by_contra! hn
  have hfix : blockPinch (projector v) = projector v := by
    apply Matrix.ext
    intro i j
    by_cases hij : i.1 = j.1
    · simp [blockPinch, hij]
    · by_cases hi : v i = 0
      · simp [blockPinch, hij, projector, vecMulVec, hi]
      · simp [blockPinch, hij, projector, vecMulVec, hn i j hij hi]
  simp [gain, hfix] at h

theorem common_projector_of_positive_gain_equality (i₀ : X × B) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (v : I → X × B → ℂ)
    (hv : ∀ i, amplitude (v i) (v i) = 1)
    (hpos : 0 < gain (∑ i, w i • projector (v i)))
    (he : gain (∑ i, w i • projector (v i)) = ∑ i, w i * gain (projector (v i))) :
    ∃ k, 0 < w k ∧ ∀ j, 0 < w j → projector (v j) = projector (v k) := by
  classical
  have hA i : (projector (v i)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  have htr i : (projector (v i)).trace = 1 := by
    change (∑ k, v i k * star (v i k)) = 1
    simpa only [amplitude, dotProduct, Pi.star_apply, mul_comm] using hv i
  obtain ⟨k, hk⟩ : ∃ k, 0 < w k * gain (projector (v k)) := by
    by_contra! h
    exact (he ▸ hpos).not_ge (Finset.sum_nonpos (fun i _ ↦ h i))
  have hwk : 0 < w k := lt_of_le_of_ne (hw k) (fun h ↦ by simp [← h] at hk)
  obtain ⟨a,b,hab,ha,hb⟩ := coherent_coords _ (pos_of_mul_pos_right hk (hw k))
  refine ⟨k, hwk, ?_⟩
  intro j hwj
  apply projector_eq_of_cross_block _ _ (hv k) (hv j) a b hab ha hb
  intro z s hzero hflip
  let f (i : I) (t : X → Bool) := w i * orbit (projector (v i)) (WithLp.toLp 2 z) t
  have hf i t : 0 ≤ f i t := mul_nonneg (hw i)
    (quadratic_nonnegative ((hA i).mul_mul_conjTranspose_same _) _)
  have hr := orbit_ratios_of_gap_equality f hf
    (orbit_gap_eq_of_gain_eq i₀ w hw hs (fun i ↦ projector (v i)) hA htr he _)
  have hval i t : f i t = w i * (Complex.normSq (amplitude (signed t (v i)) z) / 2) := by
    unfold f orbit
    rw [signed_projector, quadratic_projector]
  let e : X → Bool := fun _ ↦ false
  have heval i : f i e = w i * (Complex.normSq (amplitude (v i) z) / 2) := by
    rw [hval]
    rw [show signed e (v i) = v i by funext b; simp [signed, e, blockSign]]
  have hke : f k e = 0 := by rw [heval, hzero]; simp
  have hks : f k s ≠ 0 := by
    rw [hval]
    exact mul_ne_zero hwk.ne' (div_ne_zero (Complex.normSq_eq_zero.not.mpr hflip) (by norm_num))
  have hbk : finiteAverage (f k) ≠ 0 := by
    intro hz
    exact hks (congrFun ((average_zero_iff (f k) (hf k)).mp hz) s)
  have hr' := hr j k e
  rw [hke, zero_mul] at hr'
  have hje := (mul_eq_zero.mp hr').resolve_right hbk
  rw [heval] at hje
  by_contra hn
  exact (mul_ne_zero hwj.ne' (div_ne_zero (Complex.normSq_eq_zero.not.mpr hn) (by norm_num))) hje

theorem projector_of_positive_gain_equality (i₀ : X × B) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (v : I → X × B → ℂ)
    (hv : ∀ i, amplitude (v i) (v i) = 1)
    (hpos : 0 < gain (∑ i, w i • projector (v i)))
    (he : gain (∑ i, w i • projector (v i)) = ∑ i, w i * gain (projector (v i))) :
    ∃ u, amplitude u u = 1 ∧ (∑ i, w i • projector (v i)) = projector u := by
  obtain ⟨k, _, hall⟩ := common_projector_of_positive_gain_equality i₀ w hw hs v hv hpos he
  have hterm i : w i • projector (v i) = w i • projector (v k) := by
    by_cases hi : w i = 0
    · simp [hi]
    · rw [hall i (lt_of_le_of_ne (hw i) (Ne.symm hi))]
  refine ⟨v k, hv k, ?_⟩
  simp_rw [hterm]
  rw [← Finset.sum_smul, hs, one_smul]

theorem rank_one_of_positive_gain_equality (i₀ : X × B) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (v : I → X × B → ℂ)
    (hv : ∀ i, amplitude (v i) (v i) = 1)
    (hpos : 0 < gain (∑ i, w i • projector (v i)))
    (he : gain (∑ i, w i • projector (v i)) = ∑ i, w i * gain (projector (v i))) :
    (∑ i, w i • projector (v i)).rank = 1 := by
  obtain ⟨u, hu, heq⟩ := projector_of_positive_gain_equality i₀ w hw hs v hv hpos he
  rw [heq, projector_rank_one u hu]

theorem pure_gain_zero_iff_single_block (v : X × B → ℂ) (hv : amplitude v v = 1) :
    gain (projector v) = 0 ↔ ∃ x, ∀ k : X × B, k.1 ≠ x → v k = 0 := by
  constructor
  · intro hz
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      simp [amplitude, dotProduct, h] at hv
    refine ⟨i.1, ?_⟩
    intro j hj
    by_contra hvj
    obtain ⟨s, d, hd, hs⟩ := exists_separating_sign v i j hj.symm hi hvj
    let z : EuclideanSpace ℂ (X × B) := WithLp.toLp 2 d
    let e : X → Bool := fun _ ↦ false
    have hA : (projector v).PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
    have ht : (projector v).trace = 1 := by
      simpa only [projector, Matrix.trace_vecMulVec, amplitude, dotProduct_comm] using hv
    have hgap := orbit_gap_zero_of_gain_zero i _ hA ht hz z
    have heq := orbit_constant_of_zero_gap _ (fun t ↦
      quadratic_nonnegative (hA.mul_mul_conjTranspose_same (signUnitary t)) z) hgap e s
    have he : signed e v = v := by funext k; simp [signed, e, blockSign]
    change orbit (projector v) (WithLp.toLp 2 d) e =
      orbit (projector v) (WithLp.toLp 2 d) s at heq
    simp only [orbit, signed_projector, quadratic_projector, he, hd, Complex.normSq_zero,
      zero_div] at heq
    exact (div_ne_zero (Complex.normSq_eq_zero.not.mpr hs) (by norm_num)) heq.symm
  · rintro ⟨x, hx⟩
    have hfix : blockPinch (projector v) = projector v := by
      apply Matrix.ext
      intro i j
      by_cases hij : i.1 = j.1
      · simp [blockPinch, hij]
      · by_cases hi : i.1 = x
        · have hj : j.1 ≠ x := fun h ↦ hij (hi.trans h.symm)
          simp [blockPinch, hij, projector, vecMulVec, hx j hj]
        · simp [blockPinch, hij, projector, vecMulVec, hx i hi]
    simp [gain, hfix]

theorem pinching_equality_iff (i₀ : X × B) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (v : I → X × B → ℂ) (hv : ∀ i, amplitude (v i) (v i) = 1) :
    gain (∑ i, w i • projector (v i)) = ∑ i, w i * gain (projector (v i)) ↔
      (∀ i, 0 < w i → ∃ x, ∀ k : X × B, k.1 ≠ x → v i k = 0) ∨
      (∃ k, 0 < w k ∧ ∀ j, 0 < w j → projector (v j) = projector (v k)) := by
  let A i := projector (v i)
  let T := ∑ i, w i • A i
  have hp i : (A i).PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  have ht i : (A i).trace = 1 := by
    change (∑ k, v i k * star (v i k)) = 1
    simpa only [amplitude, dotProduct, Pi.star_apply, mul_comm] using hv i
  have hdom := (actual_pinching_gap_laws i₀).1
  have hT := hdom.1.sum_mem (fun i _ ↦ hw i) hs (fun i _ ↦ And.intro (hp i) (ht i))
  have hnon : 0 ≤ gain T := (actual_pinching_gap_laws i₀).2 _ hT.1 hT.2
  have hle : gain T ≤ ∑ i, w i * gain (A i) := hdom.map_sum_le
    (fun i _ ↦ hw i) hs (fun i _ ↦ And.intro (hp i) (ht i))
  have hterm i : 0 ≤ w i * gain (A i) := mul_nonneg (hw i)
    ((actual_pinching_gap_laws i₀).2 _ (hp i) (ht i))
  constructor
  · intro he
    by_cases hpos : 0 < gain T
    · exact Or.inr (common_projector_of_positive_gain_equality i₀ w hw hs v hv hpos he)
    · left
      have hz := le_antisymm (le_of_not_gt hpos) hnon
      have hsum : ∑ i, w i * gain (A i) = 0 := he.symm.trans hz
      intro i hi
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hterm j)).mp hsum i
        (Finset.mem_univ _)
      exact (pure_gain_zero_iff_single_block _ (hv i)).mp ((mul_eq_zero.mp h).resolve_left hi.ne')
  · rintro (h | ⟨k, _, h⟩)
    · have hz : ∑ i, w i * gain (A i) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        by_cases hi : w i = 0
        · rw [hi, zero_mul]
        · exact mul_eq_zero_of_right _ ((pure_gain_zero_iff_single_block _ (hv i)).mpr
            (h i (lt_of_le_of_ne (hw i) (Ne.symm hi))))
      exact le_antisymm hle (hz.trans_le hnon)
    · have hM i : w i • A i = w i • A k := by
        by_cases hi : w i = 0
        · simp [hi]
        · exact congrArg (w i • ·) (h i (lt_of_le_of_ne (hw i) (Ne.symm hi)))
      have hC i : w i * gain (A i) = w i * gain (A k) := by
        by_cases hi : w i = 0
        · simp [hi]
        · exact congrArg (fun M ↦ w i * gain M) (h i (lt_of_le_of_ne (hw i) (Ne.symm hi)))
      change gain (∑ i, w i • A i) = ∑ i, w i * gain (A i)
      simp_rw [hM, hC]
      rw [← Finset.sum_smul, ← Finset.sum_mul, hs, one_smul, one_mul]

end Papers.arxiv_2611_30220.Pinching
