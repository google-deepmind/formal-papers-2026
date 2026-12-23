module

/-
Formalization of Lemma 4.29 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.ColorVertex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Poisson Bethe bound at the endpoint

Identify the two terms with the vertex and edge integrals in Definition 2.7.
The moment bounds also supply integrability for arbitrary Poisson means.
-/

public section
namespace Papers.arxiv_2610_40510.ColorEntropy

open MeasureTheory ProbabilityTheory Finset
open scoped Finset Papers.arxiv_2610_40510

variable {q : ℕ} {ν : Law q}

lemma uniform_mean (hq : 2 ≤ q) (d : ℕ) (a : Fin q) :
    ((pottsKernel d q).π (0 : ℂ) a).re = 1 / (q : ℝ) := by
  simpa only [Complex.ofReal_zero] using
    (Interpolation.pottsKernel_real_props d hq (le_refl (0 : ℝ))).2.1 a

lemma balanced_of_mem (hq : 2 ≤ q) {d : ℕ}
    (hν : ν ∈ CavityMessageDist (fun a => ((pottsKernel d q).π (0 : ℂ) a).re)) :
    Balanced ν := fun a => (hν a).trans (uniform_mean hq d a)

private lemma vertex_eq (hq : 2 ≤ q) (d k : ℕ) (x : Fin k → Msg q) :
    cavityVertexFactor (pottsKernel d q) k 0 x = (∑ a, ev k x (W a)) / q := by
  simp only [cavityVertexFactor, Complex.ofReal_zero, uniform_mean hq d, row_factor hq,
    ev_W, ← sum_div, one_div, inv_mul_eq_div]

private lemma vertex_scaled (hq : 2 ≤ q) (d k : ℕ) (x : Fin k → Msg q) :
    q * ent (cavityVertexFactor (pottsKernel d q) k 0 x) = ev k x (block univ) := by
  have hq0 : (0 : ℝ) < q := by positivity
  rw [vertex_eq hq, ev_block, shift_eq hq0, ent, ← mul_assoc, mul_div_cancel₀ _ hq0.ne']

lemma bethe_scaled (hq : 2 ≤ q) (hν : Balanced ν) (d k : ℕ) :
    q * betheFunctionalInt (pottsKernel d q) k 0 ν =
      atDegree ν k (block univ) - (k : ℝ) * ((∑ a, edge ν a) / (2 * (q - 1))) := by
  change q * ((∫ x, ent (cavityVertexFactor (pottsKernel d q) k 0 x)
      ∂Measure.pi fun _ => (ν : Measure (Msg q))) -
    k / 2 * ∫ w, ent (cavityEdgeFactor (pottsKernel d q) 0 w.1 w.2) ∂pairs ν) = _
  rw [edge_entropy hq hν, mul_sub, ← integral_const_mul]
  simp_rw [vertex_scaled hq]
  rw [atDegree_def]
  have hq0 : (0 : ℝ) < q := by positivity
  have hd := q_sub_pos hq
  congr 1
  field_simp

lemma integrable_bethe (hq : 2 ≤ q) (hν : Balanced ν) (d : ℕ) (r : ℝ) :
    Integrable (fun k => betheFunctionalInt (pottsKernel d q) k 0 ν)
      (poissonMeasure r.toNNReal) := by
  have hq0 : (0 : ℝ) < q := by positivity
  have h := ((integrable_degree ν r (block univ)).sub' ((poisson_nat r.toNNReal).1.mul_const
    ((∑ a, edge ν a) / (2 * (q - 1))))).const_mul (q : ℝ)⁻¹
  exact h.congr (ae_of_all _ fun k => by
    dsimp only
    rw [← bethe_scaled hq hν d, inv_mul_cancel_left₀ hq0.ne'])

lemma bethe_zero (hq : 2 ≤ q) (hν : Balanced ν) (d : ℕ) :
    betheFunctionalInt (pottsKernel d q) 0 0 ν = 0 := by
  have h0 : atDegree ν 0 (block univ) = 0 := by
    have hq0 : (0 : ℝ) < q := by positivity
    rw [atDegree_def, BetheVariation.iid_zero, ev_block, shift_eq hq0]
    simp [ev_W, hq0.ne']
  have he := bethe_scaled hq hν d 0
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  simpa [h0, hq0] using he

theorem endpoint_bound (h : Large q) (hν : Balanced ν) (d : ℕ) :
    (∫ k : ℕ, betheFunctionalInt (pottsKernel d q) k 0 ν
      ∂poissonMeasure (endpoint q).toNNReal) ≤ 0 := by
  obtain ⟨t, ht, he⟩ := endpoint_regime h
  apply nonpos_of_mul_nonpos_right _ h.qpos
  rw [← he, ← integral_const_mul]
  simp_rw [bethe_scaled h.two hν d]
  rw [integral_sub (integrable_degree ν (rate q t) (block univ))
    ((poisson_nat _).1.mul_const _), integral_mul_const, (poisson_nat _).2,
    Real.coe_toNNReal _ (rate_pos h.two ht.pos).le, ← avg_def, sub_nonpos]
  refine (vertex_bound ht hν).trans_eq ?_
  have hd := q_sub_pos h.two
  rw [rate]
  field_simp

end Papers.arxiv_2610_40510.ColorEntropy
