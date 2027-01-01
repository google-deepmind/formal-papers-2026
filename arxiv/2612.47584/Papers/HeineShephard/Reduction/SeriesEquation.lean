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

public import Papers.HeineShephard.Reduction.WordSeries

/-!
# The state equation (6.9) and uniqueness

Right concatenation accounts for all words once, except for the one
unwanted word consisting of a single zero. Subtracting its contribution
gives the inhomogeneous term. The same column bound as in (6.8) gives
a contraction in the sum of the six support-function norms.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Arithmetic.Radix

open Binary Finset Filter Matrix VolumePolynomials.BodySupport
open scoped Topology

/-- Split a word into the empty case or a first letter and remaining word. -/
private def wordDecomposition : Unit ⊕ (Fin 4 × Digits) ≃ Digits where
  toFun
    | .inl _ => []
    | .inr p => p.1 :: p.2
  invFun
    | [] => .inl ()
    | a :: w => .inr (a, w)
  left_inv := by rintro (⟨⟩ | ⟨a,w⟩) <;> rfl
  right_inv := by intro w; cases w <;> rfl

/-- Splitting the full free monoid into the empty word and the first-letter
classes, with absolute convergence explicitly supplied. -/
private theorem tsum_words (f : Digits → ℝ) (hf : Summable f) :
    (∑' w, f w) = f [] + ∑ a : Fin 4, ∑' w, f (a :: w) := by
  have h := wordDecomposition.summable_iff.mpr hf
  have hleft := h.comp_injective Sum.inl_injective
  have hright := h.comp_injective Sum.inr_injective
  change Summable (fun _ : Unit => f []) at hleft
  change Summable (fun p : Fin 4 × Digits => f (p.1 :: p.2)) at hright
  calc
    (∑' w, f w) = ∑' x : Unit ⊕ (Fin 4 × Digits), f (wordDecomposition x) :=
      (wordDecomposition.tsum_eq f).symm
    _ = (∑' _ : Unit, f []) + ∑' p : Fin 4 × Digits, f (p.1 :: p.2) :=
      hleft.tsum_sum hright
    _ = f [] + ∑ a : Fin 4, ∑' w, f (a :: w) := by
      rw [hright.tsum_prod]
      simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]

variable (U V : Tiles)

/-- The correction term at the empty string, excluding the redundant zero digit. -/
def q : Column :=
  mass U V [] - (4 * r U V) • (transition (U 0) (V 0) *ᵥ mass U V [])

private def term (j : Fin 6) (l : L2) : Digits → ℝ :=
  {w | Normal w}.indicator (fun w => (mass U V w j : ℝ) * max (l (dir w)) 0)

private theorem full_sum (j : Fin 6) (l : L2) :
    HasSum (term U V j l) (signed (weight U V j) l) := by
  apply (hasSum_subtype_iff_indicator (s := {w | Normal w})).mp
  exact (term_sum (weight_sum U V j) l).hasSum

private theorem next_term (j : Fin 6) (l : L2) (a : Digit) (w : Digits) :
    term U V j l (a :: w) =
      (r U V : ℝ) * (∑ i, (transition (U a) (V a) j i : ℝ) * term U V i (l.comp (R a)) w) -
        if a = 0 ∧ w = [] then (mass U V [0] j : ℝ) * max (l (dir [])) 0 else 0 := by
  have he : (mass U V (a :: w) j : ℝ) * max (l (dir (a :: w))) 0 =
      (r U V : ℝ) * ∑ i, (transition (U a) (V a) j i : ℝ) *
        ((mass U V w i : ℝ) * max ((l.comp (R a)) (dir w)) 0) := by
    rw [mass_cons, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
    push_cast
    simp only [Function.comp_apply, R_dir, map_smul, smul_eq_mul,
      show max (4 * l (dir (a :: w))) 0 = 4 * max (l (dir (a :: w))) 0 by
        rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4), mul_zero]]
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    ring
  by_cases hw : w = []
  · subst w
    by_cases ha : a = 0
    · subst a
      rw [show dir [0] = dir [] by simp [dir, slope]] at he
      simp only [term, Set.indicator, Set.mem_ofPred, normal_nil, ite_true, ← he]
      simp [Normal]
    · simpa [term, Normal, ha] using he
  · by_cases hn : Normal w
    · simpa [term, hn, hw, normal_cons a hw] using he
    · simp [term, hn, hw, normal_cons a hw]

private theorem tail (j : Fin 6) (l : L2) (a : Digit) :
    (∑' w : Digits, term U V j l (a :: w)) =
      (r U V : ℝ) * (∑ i, (transition (U a) (V a) j i : ℝ) *
        signed (weight U V i) (l.comp (R a))) -
      if a = 0 then (mass U V [0] j : ℝ) * max (l (dir [])) 0 else 0 := by
  let c := (mass U V [0] j : ℝ) * max (l (dir [])) 0
  have hs (i : Fin 6) := (full_sum U V i (l.comp (R a))).mul_left
    (transition (U a) (V a) j i : ℝ)
  have hz : HasSum (fun w : Digits => if a = 0 ∧ w = [] then c else 0)
      (if a = 0 then c else 0) := by
    by_cases ha : a = 0
    · simpa [ha] using hasSum_ite_eq ([] : Digits) c
    · simp [ha]
  simp_rw [next_term]
  exact (((hasSum_sum (s := univ) (fun i _ => hs i)).mul_left _).sub hz).tsum_eq

/-- Equation (6.9) on support functions with the origin as lowest point. -/
def Equation (F : Fin 6 → L2 → ℝ) : Prop :=
  ∀ j l, F j l = (q U V j : ℝ) * max (l (0, 1)) 0 +
    (r U V : ℝ) * ∑ a, ∑ i, (transition (U a) (V a) j i : ℝ) * F i (l.comp (R a))

theorem equation : Equation U V (fun j => signed (weight U V j)) := by
  intro j l
  dsimp only
  have h := full_sum U V j l
  rw [← h.tsum_eq, tsum_words _ h.summable]
  simp_rw [tail]
  rw [sum_sub_distrib, ← mul_sum]
  have hq : q U V = mass U V [] - mass U V [0] := by rw [mass_cons, q]
  simp only [hq, Pi.sub_apply, Rat.cast_sub, sum_ite_eq', mem_univ, ite_true,
    term, Set.indicator, Set.mem_ofPred, normal_nil, dir, slope]
  ring

private theorem col_bound (P : Transition) (x : Fin 6 → ℝ) :
    ∑ j, |∑ i, (P j i : ℝ) * x i| ≤ (columnNorm P : ℝ) * ∑ i, |x i| := by
  refine (sum_le_sum (fun j _ => abs_sum_le_sum_abs (fun i => (P j i : ℝ) * x i) univ)).trans ?_
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro i _
  simp_rw [abs_mul, ← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  simpa [columnNorm] using (Rat.cast_le (K := ℝ)).mpr
    (le_sup' (fun k => ∑ j, |P j k|) (mem_univ i))

private theorem contract {f g : Fin 6 → L2 → ℝ} (hf : Equation U V f) (hg : Equation U V g)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ l, ∑ j, |f j l - g j l| ≤ B * ‖l‖) (l : L2) :
    ∑ j, |f j l - g j l| ≤ 1 / 2 * B * ‖l‖ := by
  have hr : 0 ≤ (r U V : ℝ) := Rat.cast_nonneg.mpr (r_pos U V).le
  simp only [hf _ l, hg _ l, add_sub_add_left_eq_sub, ← mul_sub, ← sum_sub_distrib,
    abs_mul, abs_of_nonneg hr, ← mul_sum]
  have he : 4 * (r U V : ℝ) * L U V = 1 / 2 := by simpa using
    (congrArg (fun t : ℚ => (t : ℝ)) (contraction U V))
  rw [← he, show 4 * (r U V : ℝ) * L U V * B * ‖l‖ =
    (r U V : ℝ) * ((L U V : ℝ) * (B * (4 * ‖l‖))) by ring]
  apply mul_le_mul_of_nonneg_left _ hr
  refine (sum_le_sum (fun j _ => abs_sum_le_sum_abs _ _)).trans ?_
  rw [sum_comm, L, Rat.cast_sum, sum_mul]
  apply sum_le_sum
  intro a _
  refine (col_bound _ _).trans ?_
  have hc : ‖l.comp (R a)‖ ≤ 4 * ‖l‖ := by
    rw [mul_comm]
    exact (l.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
      ((R a).opNorm_le_bound (by norm_num) (R_norm a)) (norm_nonneg l))
  refine mul_le_mul_of_nonneg_left ((h _).trans (mul_le_mul_of_nonneg_left hc hb)) ?_
  exact Rat.cast_nonneg.mpr ((sum_nonneg (fun _ _ => abs_nonneg _)).trans
    (le_sup' (fun k => ∑ j, |transition (U a) (V a) j k|) (mem_univ 0)))

/-- Every solution by compact convex sets has the signed sums as its support functions. -/
theorem unique {Z : Fin 6 → K2} (hz : Equation U V (fun j => support (Z j)))
    (j : Fin 6) (l : L2) : support (Z j) l = signed (weight U V j) l := by
  let B := ∑ i, (dist (Z i) 0 + ∑' w, |weight U V i w|)
  have hp : 0 ≤ B := sum_nonneg fun _ _ =>
    add_nonneg dist_nonneg (tsum_nonneg fun _ => abs_nonneg _)
  have he (k : ℕ) (u : L2) :
      ∑ i, |support (Z i) u - signed (weight U V i) u| ≤ (1 / 2)^k * B * ‖u‖ := by
    induction k generalizing u with
    | succ k ih =>
      rw [pow_succ', mul_assoc (1 / 2 : ℝ)]
      exact contract U V hz (equation U V) (by positivity) ih u
    | zero =>
      rw [pow_zero, one_mul, show B = _ from rfl, sum_mul]
      apply sum_le_sum
      intro i _
      rw [add_mul]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · have h₁ := support_le_add_norm_mul_dist (Z i) 0 u
        have h₂ := support_le_add_norm_mul_dist 0 (Z i) u
        rw [MixedVolume.SeriesSupport.support_zero] at h₁ h₂
        rw [dist_comm] at h₂
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [← Real.norm_eq_abs, signed, ← tsum_mul_right]
        have h := term_sum (weight_sum U V i) u
        refine (norm_tsum_le_tsum_norm h.norm).trans
          (h.norm.tsum_le_tsum ?_ ((weight_sum U V i).mul_right _))
        intro w
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (le_max_right (u (dir w.val)) 0)]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have h' := u.le_opNorm (dir w.val)
        rw [Real.norm_eq_abs, dir_norm, mul_one] at h'
        exact max_le ((le_abs_self _).trans h') (norm_nonneg _)
  have hlim : Tendsto (fun k : ℕ => (1 / 2)^k * B * ‖l‖) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).mul_const B).mul_const ‖l‖
  have ht := ge_of_tendsto hlim (Eventually.of_forall fun k => he k l)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    ((single_le_sum (fun i _ => abs_nonneg _) (mem_univ j)).trans ht))

end Papers.HeineShephard.Arithmetic.Radix
end
