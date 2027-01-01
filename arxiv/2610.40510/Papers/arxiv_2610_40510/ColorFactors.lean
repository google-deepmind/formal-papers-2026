module

/-
Formalization of Lemma 4.29 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.ColorTilt
public import Papers.arxiv_2610_40510.InterpolationPotts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized cavity factors and the coordinate entropy decomposition

For a color `a`, a single neighbor contributes a mean-one factor `v a`. On the
edge, two independent messages contribute the same affine function of their
overlap. Splitting the entropy of this overlap into coordinates allows us to
use the two separate edge bounds.
-/

public section
namespace Papers.arxiv_2610_40510.ColorEntropy

open MeasureTheory Finset BetheVariation
open scoped Finset Papers.arxiv_2610_40510

variable {q : ℕ} {ν : Law q}

/-- The one-neighbor likelihood ratio when the root has color `a`. -/
@[expose] noncomputable def v (a : Fin q) (x : Msg q) : ℝ := c q * (1 - x.1 a)

lemma v_cts (a : Fin q) : Continuous (v a) :=
  continuous_const.mul (continuous_const.sub (coord_cts a))

lemma v_nonneg (hq : 2 ≤ q) (a : Fin q) (x : Msg q) : 0 ≤ v a x :=
  mul_nonneg (c_pos hq).le (sub_nonneg.mpr (coord_le x a))

lemma v_le (hq : 2 ≤ q) (a : Fin q) (x : Msg q) : v a x ≤ 2 :=
  (mul_le_of_le_one_right (c_pos hq).le (sub_le_self _ (x.2.1 a))).trans (c_bounds hq).2

lemma v_mean (hq : 2 ≤ q) (hν : Balanced ν) (a : Fin q) :
    ∫ x, v a x ∂(ν : Measure (Msg q)) = 1 := by
  unfold v
  rw [integral_const_mul, integral_sub (integrable_const _) (int_cts (coord_cts a)),
    mean_coord hν, integral_const, probReal_univ, one_smul, ← c_inv hq,
    mul_inv_cancel₀ (c_pos hq).ne']

lemma v_pair_mean (hq : 2 ≤ q) (hν : Balanced ν) (a b : Fin q) :
    ∫ x, v a x * v b x ∂(ν : Measure (Msg q)) = 1 + c q ^ 2 / q * p ν a b := by
  have he (x : Msg q) : v a x * v b x = c q ^ 2 * ((1 - x.1 a - x.1 b) + x.1 a * x.1 b) := by
    unfold v; ring
  have ha := int_cts (μ := (ν : Measure (Msg q))) (coord_cts a)
  have hb := int_cts (μ := (ν : Measure (Msg q))) (coord_cts b)
  have h1 := (integrable_const (μ := (ν : Measure (Msg q))) (1 : ℝ)).sub' ha
  simp_rw [he]
  rw [integral_const_mul, integral_add (h1.sub' hb) (int_cts (coord_mul_cts a b)),
    integral_sub h1 hb, integral_sub (integrable_const _) ha, integral_const, probReal_univ,
    one_smul, mean_coord hν, mean_coord hν, p, row, c]
  have hd := q_sub_pos hq
  have hq0 : (0 : ℝ) < q := by positivity
  field_simp
  ring

lemma g_cts : Continuous g :=
  (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).add continuous_id

private lemma mean_entropy {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [CompactSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (hq : 2 ≤ q) {u : X → ℝ} (h : Continuous u) (hu : ∫ x, u x ∂μ = 1 / (q : ℝ)) :
    ∫ x, ent (c q * (1 - u x)) ∂μ =
      (q * (∫ x, g (u x) ∂μ) - f (1 / (q : ℝ))) / ((q : ℝ) - 1) := by
  have he (x) : ent (c q * (1 - u x)) =
      c q * (g (u x) - u x) + ent (c q) * (1 - u x) := by
    rw [ent_mul, g, add_sub_cancel_right]; rfl
  have hg : Continuous fun x => g (u x) := g_cts.comp h
  have hi := int_cts (μ := μ) h
  have hg' := int_cts (μ := μ) hg
  have h1 := (integrable_const (μ := μ) (1 : ℝ)).sub' hi
  simp_rw [he]
  rw [integral_add ((hg'.sub' hi).const_mul _) (h1.const_mul _), integral_const_mul,
    integral_const_mul, integral_sub hg' hi, integral_sub (integrable_const _) hi,
    integral_const, probReal_univ, one_smul, hu, f_base hq, H, ent, c]
  have hd := q_sub_pos hq
  have hq0 : (0 : ℝ) < q := by positivity
  field_simp
  ring

lemma v_entropy (hq : 2 ≤ q) (hν : Balanced ν) (a : Fin q) :
    ∫ x, ent (v a x) ∂(ν : Measure (Msg q)) = theta ν a / ((q : ℝ) - 1) :=
  mean_entropy hq (coord_cts a) (mean_coord hν a)

private lemma overlap_mean (hq : 2 ≤ q) (hν : Balanced ν) :
    ∫ w, overlap w ∂pairs ν = 1 / (q : ℝ) := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hc (a : Fin q) : Continuous fun w : Msg q × Msg q => w.1.1 a * w.2.1 a :=
    ((coord_cts a).comp continuous_fst).mul ((coord_cts a).comp continuous_snd)
  unfold overlap pairs
  rw [integral_finsetSum _ (fun a _ => int_cts (hc a))]
  have he (a : Fin q) : ∫ w, w.1.1 a * w.2.1 a ∂pairs ν = 1 / (q : ℝ) * (1 / (q : ℝ)) := by
    rw [pairs, integral_prod_mul (fun x : Msg q => x.1 a) (fun x : Msg q => x.1 a),
      mean_coord hν]
  unfold pairs at he
  simp_rw [he]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private lemma sum_edge (ν : Law q) :
    ∑ a, edge ν a =
      (q : ℝ) ^ 2 * (∫ w, g (overlap w) ∂pairs ν) - q * f (1 / (q : ℝ)) := by
  have := pairs_prob ν
  have hc (a : Fin q) :
      Continuous fun w : Msg q × Msg q => w.1.1 a * w.2.1 a * f (overlap w) :=
    (((coord_cts a).comp continuous_fst).mul ((coord_cts a).comp continuous_snd)).mul
      (cont_f.comp_continuous (overlap_cts q) overlap_bounds)
  simp only [edge, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← integral_finsetSum _ (fun a _ => int_cts (hc a)), ← sum_mul]
  simp_rw [← show ∀ w : Msg q × Msg q, overlap w = ∑ a, w.1.1 a * w.2.1 a from fun _ => rfl,
    mul_f]

lemma row_factor (hq : 2 ≤ q) (d : ℕ) (a : Fin q) (x : Msg q) :
    ∑ b, ((pottsKernel d q).M (0 : ℂ) a b).re * x.1 b = v a x := by
  have hm := (Interpolation.pottsKernel_real_props d hq (le_refl (0 : ℝ))).2.2.2.2
  have h (b) : ((pottsKernel d q).M (0 : ℂ) a b).re * x.1 b =
      c q * x.1 b - (if b = a then c q * x.1 b else 0) := by
    have hb := hm a b
    rw [Complex.ofReal_zero] at hb
    by_cases he : b = a
    · rw [hb]; simp [he]
    simp [hb, he, Ne.symm he, c]
  simp only [h, sum_sub_distrib, ← mul_sum, x.2.2, sum_ite_eq', mem_univ, ↓reduceIte, v,
    mul_sub]

lemma cavity_edge (hq : 2 ≤ q) (d : ℕ) (w : Msg q × Msg q) :
    cavityEdgeFactor (pottsKernel d q) 0 w.1 w.2 = c q * (1 - overlap w) := by
  unfold cavityEdgeFactor
  simp only [Complex.ofReal_zero, mul_assoc, ← mul_sum, row_factor hq]
  simp only [v, mul_left_comm (_ : ℝ) (c q), ← mul_sum, mul_sub, mul_one,
    sum_sub_distrib, ← sum_mul, w.1.2.2, one_mul, overlap]

/-- Exact conversion from the mean edge entropy to the sum of coordinate costs. -/
lemma edge_entropy (hq : 2 ≤ q) (hν : Balanced ν) (d : ℕ) :
    (∫ w : Msg q × Msg q, ent (cavityEdgeFactor (pottsKernel d q) 0 w.1 w.2)
      ∂pairs ν) = (∑ a, edge ν a) / ((q : ℝ) * (q - 1)) := by
  have := pairs_prob ν
  simp_rw [cavity_edge hq d]
  rw [mean_entropy hq (overlap_cts q) (overlap_mean hq hν), sum_edge]
  have hd := q_sub_pos hq
  have hq0 : (0 : ℝ) < q := by positivity
  field_simp

end Papers.arxiv_2610_40510.ColorEntropy
