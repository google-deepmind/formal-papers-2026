module

/-
Formalization of Lemmas 4.5 and 4.25 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.VariationalBridges
public import Papers.arxiv_2610_40510.InterpolationMeasures
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Monoid

/-!
# Potts interpolation

Express the physical edge and site weights in the normalization of the Bethe kernel.
The deterministic terms from rescaling the two moments give exactly the Bethe free energy.
-/

public section
namespace Papers.arxiv_2610_40510
open Filter MeasureTheory Topology
open scoped Papers.arxiv_2610_40510

/-- Fractional-moment Potts upper-bound functional `H_m(β)` (Section 4.4, Eq. 33). -/
@[expose] noncomputable def pottsFracUpper (d q : ℕ) (β m : ℝ)
    (ν : ProbabilityMeasure (Simplex (Fin q))) : ℝ :=
  (pottsPhi d q (β : ℂ)).re +
    (1 / m) * Real.log (∫ μ : Fin d → Simplex (Fin q),
      (cavityVertexFactor (pottsKernel d q) d β μ) ^ m
      ∂Measure.pi (fun _ : Fin d => (ν : Measure (Simplex (Fin q))))) -
    ((d : ℝ) / (2 * m)) * Real.log (∫ p : Simplex (Fin q) × Simplex (Fin q),
      (cavityEdgeFactor (pottsKernel d q) β p.1 p.2) ^ m
      ∂((ν : Measure (Simplex (Fin q))).prod (ν : Measure (Simplex (Fin q)))))

namespace Interpolation

private lemma simplex_coord_cont {Ω : Type*} [Fintype Ω] (a : Ω) :
    Continuous (fun μ : Simplex Ω => μ.1 a) :=
  (continuous_apply a).comp continuous_subtype_val

private lemma simplex_coord_le_one_potts {Ω : Type*} [Fintype Ω] (μ : Simplex Ω) (a : Ω) :
    μ.1 a ≤ 1 :=
  (Finset.single_le_sum (fun b _ => μ.2.1 b) (Finset.mem_univ a)).trans_eq μ.2.2

lemma pottsPhi_re (d : ℕ) {q : ℕ} (hq : 2 ≤ q) {β : ℝ} (hβ0 : 0 ≤ β) :
    (pottsPhi d q (β : ℂ)).re =
      Real.log (q : ℝ) + ((d : ℝ) / 2) * Real.log (((q : ℝ) - 1 + β) / (q : ℝ)) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden : 0 < (q : ℝ) - 1 + β := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  have hC : pottsPhi d q (β : ℂ) =
      ((Real.log (q : ℝ) + ((d : ℝ) / 2) * Real.log (((q : ℝ) - 1 + β) / (q : ℝ)) : ℝ) : ℂ) := by
    simp only [pottsPhi, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_ofNat]
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) by simp, ← Complex.ofReal_log hq0.le,
      show (((q : ℝ) : ℂ) - 1 + (β : ℂ)) / ((q : ℝ) : ℂ) =
        ((((q : ℝ) - 1 + β) / (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log (div_nonneg hden.le hq0.le)]
  rw [hC, Complex.ofReal_re]

lemma pottsKernel_real_props (d : ℕ) {q : ℕ} (hq : 2 ≤ q) {β : ℝ} (hβ0 : 0 ≤ β) :
    (∀ a b : Fin q, ((pottsKernel d q).P (β : ℂ) a b).im = 0) ∧
    (∀ a : Fin q, ((pottsKernel d q).π (β : ℂ) a).re = 1 / (q : ℝ)) ∧
    (∀ a : Fin q, 0 < ((pottsKernel d q).π (β : ℂ) a).re) ∧
    (∑ a : Fin q, ((pottsKernel d q).π (β : ℂ) a).re = 1) ∧
    (∀ a b : Fin q, ((pottsKernel d q).M (β : ℂ) a b).re =
      (q : ℝ) * (if a = b then β else 1) / ((q : ℝ) - 1 + β)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdenR : 0 < (q : ℝ) - 1 + β := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  have hdenC : (q : ℂ) - 1 + (β : ℂ) ≠ 0 := by exact_mod_cast hdenR.ne'
  have hπ : ∀ a : Fin q, ((pottsKernel d q).π (β : ℂ) a).re = 1 / (q : ℝ) := fun a => by
    rw [pottsKernel_π d (by omega) hdenC a,
      show (1 : ℂ) / (q : ℂ) = ((1 / (q : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  refine ⟨fun a b => ?_, hπ, fun a => by rw [hπ a]; positivity, ?_, fun a b => ?_⟩
  · have hC : (pottsKernel d q).P (β : ℂ) a b =
        (((if a = b then β else 1) / ((q : ℝ) * ((q : ℝ) - 1 + β)) : ℝ) : ℂ) := by
      simp only [pottsKernel]; split_ifs <;> push_cast <;> rfl
    rw [hC, Complex.ofReal_im]
  · simp_rw [hπ]; simp [hq_pos.ne']
  · rw [pottsKernel_M d (by omega) hdenC a b]
    have hC : (q : ℂ) * (if a = b then (β : ℂ) else 1) / ((q : ℂ) - 1 + (β : ℂ)) =
        (((q : ℝ) * (if a = b then β else 1) / ((q : ℝ) - 1 + β) : ℝ) : ℂ) := by
      split_ifs <;> push_cast <;> rfl
    rw [hC, Complex.ofReal_re]

lemma potts_cavity_bounds (d : ℕ) {q : ℕ} (hq : 2 ≤ q) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (∀ μ : Fin d → Simplex (Fin q),
      0 ≤ cavityVertexFactor (pottsKernel d q) d β μ ∧
      cavityVertexFactor (pottsKernel d q) d β μ ≤ ((q : ℝ) / ((q : ℝ) - 1)) ^ d) ∧
    (∀ μ₁ μ₂ : Simplex (Fin q),
      0 ≤ cavityEdgeFactor (pottsKernel d q) β μ₁ μ₂ ∧
      cavityEdgeFactor (pottsKernel d q) β μ₁ μ₂ ≤ (q : ℝ) / ((q : ℝ) - 1)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqm1 : 0 < (q : ℝ) - 1 := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  have hden : 0 < (q : ℝ) - 1 + β := by linarith
  obtain ⟨_, hπ, _, hπsum, hM⟩ := pottsKernel_real_props d hq hβ0
  have hM_nn : ∀ a b : Fin q, 0 ≤ ((pottsKernel d q).M (β : ℂ) a b).re := fun a b => by
    rw [hM a b]; split_ifs <;> positivity
  have hM_le : ∀ a b : Fin q, ((pottsKernel d q).M (β : ℂ) a b).re ≤ (q : ℝ) / ((q : ℝ) - 1) :=
    fun a b => by
      rw [hM a b]
      have hite : (if a = b then β else (1 : ℝ)) ≤ 1 := by split_ifs <;> linarith
      calc (q : ℝ) * (if a = b then β else 1) / ((q : ℝ) - 1 + β)
          ≤ (q : ℝ) * 1 / ((q : ℝ) - 1 + β) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hite hq_pos.le) hden.le
        _ ≤ (q : ℝ) / ((q : ℝ) - 1) := by
            rw [mul_one]; exact div_le_div_of_nonneg_left hq_pos.le hqm1 (by linarith)
  have hrow_nn : ∀ (a : Fin q) (μ : Simplex (Fin q)),
      0 ≤ ∑ b : Fin q, ((pottsKernel d q).M (β : ℂ) a b).re * μ.1 b := fun a μ =>
    Finset.sum_nonneg fun b _ => mul_nonneg (hM_nn a b) (μ.2.1 b)
  have hrow_le : ∀ (a : Fin q) (μ : Simplex (Fin q)),
      ∑ b : Fin q, ((pottsKernel d q).M (β : ℂ) a b).re * μ.1 b ≤ (q : ℝ) / ((q : ℝ) - 1) :=
    fun a μ => by
      calc ∑ b : Fin q, ((pottsKernel d q).M (β : ℂ) a b).re * μ.1 b
          ≤ ∑ b : Fin q, ((q : ℝ) / ((q : ℝ) - 1)) * μ.1 b :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hM_le a b) (μ.2.1 b)
        _ = (q : ℝ) / ((q : ℝ) - 1) := by rw [← Finset.mul_sum, μ.2.2, mul_one]
  refine ⟨fun μ => ⟨?_, ?_⟩, fun μ₁ μ₂ => ⟨?_, ?_⟩⟩
  · exact Finset.sum_nonneg fun a _ => mul_nonneg (by rw [hπ a]; positivity)
      (Finset.prod_nonneg fun i _ => hrow_nn a (μ i))
  · calc cavityVertexFactor (pottsKernel d q) d β μ
        ≤ ∑ a : Fin q, ((pottsKernel d q).π (β : ℂ) a).re *
            ∏ _ : Fin d, ((q : ℝ) / ((q : ℝ) - 1)) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun i _ => hrow_nn a (μ i)) (fun i _ => hrow_le a (μ i)))
            (by rw [hπ a]; positivity)
      _ = ((q : ℝ) / ((q : ℝ) - 1)) ^ d := by
          simp_rw [Finset.prod_const, Finset.card_fin, ← Finset.sum_mul, hπsum, one_mul]
  · exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (μ₁.2.1 a) (hM_nn a b)) (μ₂.2.1 b)
  · calc cavityEdgeFactor (pottsKernel d q) β μ₁ μ₂
        = ∑ a : Fin q, μ₁.1 a * ∑ b : Fin q, ((pottsKernel d q).M (β : ℂ) a b).re * μ₂.1 b := by
          simp_rw [cavityEdgeFactor, mul_assoc, ← Finset.mul_sum]
      _ ≤ ∑ a : Fin q, μ₁.1 a * ((q : ℝ) / ((q : ℝ) - 1)) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hrow_le a μ₂) (μ₁.2.1 a)
      _ = (q : ℝ) / ((q : ℝ) - 1) := by rw [← Finset.sum_mul, μ₁.2.2, one_mul]

lemma continuous_pottsVertex (d q : ℕ) (β : ℝ) :
    Continuous (cavityVertexFactor (pottsKernel d q) d β) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_finsetProd _ fun i _ =>
    continuous_finsetSum _ fun b _ =>
      continuous_const.mul ((simplex_coord_cont b).comp (continuous_apply i)))

lemma continuous_pottsEdge (d q : ℕ) (β : ℝ) :
    Continuous (fun p : Simplex (Fin q) × Simplex (Fin q) =>
      cavityEdgeFactor (pottsKernel d q) β p.1 p.2) :=
  continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (((simplex_coord_cont a).comp continuous_fst).mul continuous_const).mul
      ((simplex_coord_cont b).comp continuous_snd)

variable {q d n : ℕ} {β m : ℝ}

private noncomputable def probVec :
    Fin q ⊕ Simplex (Fin q) → Fin q → ℝ
  | .inl s => fun i => if s = i then 1 else 0
  | .inr x => x.1

private lemma probVec_nonneg (x : Fin q ⊕ Simplex (Fin q)) (i) :
    0 ≤ probVec x i := by
  cases x with
  | inl s => simp only [probVec]; split <;> simp
  | inr x => exact x.2.1 i

private lemma probVec_sum (x : Fin q ⊕ Simplex (Fin q)) : ∑ i, probVec x i = 1 := by
  cases x with
  | inl s => simp [probVec]
  | inr x => exact x.2.2

private noncomputable def potts (q : ℕ) (hb : 0 < β) (hb1 : β < 1) :
    Model (Fin q) (Simplex (Fin q)) where
  a _ := 1
  active _ := one_pos
  r := 1 - β
  r0 := sub_nonneg.mpr hb1.le
  r1 := sub_lt_self _ hb
  v := probVec
  unit x y := by
    refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (probVec_nonneg x i) (probVec_nonneg y i),
      le_trans (Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (probVec_nonneg x i)
        ((Finset.single_le_sum (fun j _ => probVec_nonneg y j) (Finset.mem_univ i)).trans_eq
          (probVec_sum y))) (probVec_sum x).le⟩

private lemma potts_partition (hb : 0 < β) (hb1 : β < 1) (g : RegPairing d n) :
    (potts q hb hb1).partition g = (pottsPartitionFnPairing g q (β : ℂ)).re := by
  rw [Model.partition, pottsPartitionFnPairing, Complex.re_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_re, pottsMonoCountPairing,
    ← Finset.prod_pow_eq_pow_sum]
  change (∏ _ : Fin n, (1 : ℝ)) * _ = _
  rw [Finset.prod_const_one, one_mul]
  refine Finset.prod_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ x y =>
    by_cases h : u x.1 = u y.1 <;>
      simp [Model.factor, Model.bond, Model.loss, potts, probVec, h, eq_comm]

private lemma potts_row (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β < 1)
    (d : ℕ) (a : Fin q) (x : Simplex (Fin q)) :
    (potts q hb hb1).bond (.inl a) (.inr x) = (((q : ℝ) - 1 + β) / q) *
      ∑ b, ((pottsKernel d q).M (β : ℂ) a b).re * x.1 b := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hu : 0 < (q : ℝ) - 1 + β := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  have he (b : Fin q) : ((q : ℝ) - 1 + β) / q *
      (((pottsKernel d q).M (β : ℂ) a b).re * x.1 b) =
      x.1 b - (if a = b then (1 - β) * x.1 b else 0) := by
    rw [(pottsKernel_real_props d hq hb.le).2.2.2.2]
    split <;> field_simp <;> ring
  rw [Finset.mul_sum]
  simp only [he, Finset.sum_sub_distrib, x.2.2, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  simp [Model.bond, Model.loss, potts, probVec, ite_mul]

private lemma potts_vertex (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β < 1)
    (x : Fin d → Simplex (Fin q)) :
    (potts q hb hb1).vertex d x = q * (((q : ℝ) - 1 + β) / q) ^ d *
      cavityVertexFactor (pottsKernel d q) d β x := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  rw [Model.vertex, cavityVertexFactor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [potts_row hq hb hb1 d, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_fin, (pottsKernel_real_props d hq hb.le).2.1]
  change (1 : ℝ) * _ = _
  field_simp

private lemma potts_edge (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β < 1)
    (d : ℕ) (x y : Simplex (Fin q)) :
    (potts q hb hb1).bond (.inr x) (.inr y) = ((q : ℝ) - 1 + β) / q *
      cavityEdgeFactor (pottsKernel d q) β x y := by
  let A := potts q hb hb1
  calc
    _ = ∑ a, x.1 a * A.bond (.inl a) (.inr y) := by
      have hr (a) : A.bond (.inl a) (.inr y) = 1 - (1 - β) * y.1 a := by
        simp [A, Model.bond, Model.loss, potts, probVec, ite_mul]
      simp_rw [hr, mul_sub, mul_one, mul_left_comm (x.1 _) (1 - β), Finset.sum_sub_distrib,
        ← Finset.mul_sum, x.2.2]
      rfl
    _ = _ := by
      unfold cavityEdgeFactor
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [potts_row hq hb hb1 d, mul_left_comm]
      simp only [mul_assoc, Finset.mul_sum]

private lemma log_scaled_moment {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {c : ℝ} (hc : 0 < c) (hf : ∀ x, 0 ≤ f x)
    (hp : 0 < ∫ x, f x ^ m ∂μ) :
    Real.log (∫ x, (c * f x) ^ m ∂μ) = m * Real.log c + Real.log (∫ x, f x ^ m ∂μ) := by
  simp_rw [Real.mul_rpow hc.le (hf _)]
  rw [integral_const_mul, Real.log_mul (Real.rpow_pos_of_pos hc _).ne' hp.ne',
    Real.log_rpow hc]

private lemma scale_logs (hm : 0 < m) (a b V E d ε : ℝ) :
    1 / m * (m * (a + d * b) + V) - d / (2 * m) * (m * b + E) + ε =
      a + d / 2 * b + 1 / m * V - d / (2 * m) * E + ε := by
  field_simp
  ring

private lemma potts_vertex_log (d : ℕ) (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β < 1)
    {ν : ProbabilityMeasure (Simplex (Fin q))}
    (hν : ν ∈ CavityMessageDist (fun a => ((pottsKernel d q).π (β : ℂ) a).re))
    (hm : 0 < m) (hm1 : m < 1) :
    Real.log (∫ x, (potts q hb hb1).vertex d x ^ m
      ∂Measure.pi fun _ => (ν : Measure (Simplex (Fin q)))) =
      m * (Real.log q + d * Real.log (((q : ℝ) - 1 + β) / q)) +
      Real.log (∫ x, cavityVertexFactor (pottsKernel d q) d β x ^ m
        ∂Measure.pi fun _ => (ν : Measure (Simplex (Fin q)))) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hu : 0 < (q : ℝ) - 1 + β := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  have hz := div_pos hu hq0
  obtain ⟨hPr, _, hπ, hs, _⟩ := pottsKernel_real_props d hq hb.le
  obtain ⟨hv, _⟩ := potts_cavity_bounds d hq hb.le hb1.le
  have hV1 := integral_cavityVertexFactor_eq_one (pottsKernel d q) d hPr hπ hs hν
  have hvp := integral_rpow_pos_of_integral_eq_one (continuous_pottsVertex d q β).measurable
    (fun x => (hv x).1) (fun x => (hv x).2) hV1 hm hm1.le
  simp only [potts_vertex hq]
  rw [log_scaled_moment (mul_pos hq0 (pow_pos hz d)) (fun x => (hv x).1) hvp,
    Real.log_mul hq0.ne' (pow_pos hz d).ne', Real.log_pow]

private lemma potts_edge_log (d : ℕ) (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β < 1)
    {ν : ProbabilityMeasure (Simplex (Fin q))}
    (hν : ν ∈ CavityMessageDist (fun a => ((pottsKernel d q).π (β : ℂ) a).re))
    (hm : 0 < m) (hm1 : m < 1) :
    Real.log (∫ x : Simplex (Fin q) × Simplex (Fin q),
      (potts q hb hb1).bond (.inr x.1) (.inr x.2) ^ m
      ∂(ν : Measure (Simplex (Fin q))).prod (ν : Measure (Simplex (Fin q)))) =
      m * Real.log (((q : ℝ) - 1 + β) / q) +
      Real.log (∫ x : Simplex (Fin q) × Simplex (Fin q),
        cavityEdgeFactor (pottsKernel d q) β x.1 x.2 ^ m
        ∂(ν : Measure (Simplex (Fin q))).prod (ν : Measure (Simplex (Fin q)))) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hu : 0 < (q : ℝ) - 1 + β := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  have hz := div_pos hu hq0
  obtain ⟨hPr, _, hπ, hs, _⟩ := pottsKernel_real_props d hq hb.le
  obtain ⟨_, he⟩ := potts_cavity_bounds d hq hb.le hb1.le
  have hE1 := integral_cavityEdgeFactor_eq_one (pottsKernel d q) hPr hπ hs hν
  have hep := integral_rpow_pos_of_integral_eq_one (continuous_pottsEdge d q β).measurable
    (fun p => (he p.1 p.2).1) (fun p => (he p.1 p.2).2) hE1 hm hm1.le
  simp only [potts_edge hq hb hb1 d]
  exact log_scaled_moment hz (fun p => (he p.1 p.2).1) hep

private lemma potts_normalization (d : ℕ) (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β < 1)
    {ν : ProbabilityMeasure (Simplex (Fin q))}
    (hν : ν ∈ CavityMessageDist (fun a => ((pottsKernel d q).π (β : ℂ) a).re))
    (hm : 0 < m) (hm1 : m < 1) (ε : ℝ) :
    1 / m * Real.log (∫ x, (potts q hb hb1).vertex d x ^ m
      ∂Measure.pi fun _ => (ν : Measure (Simplex (Fin q)))) -
        (d : ℝ) / (2 * m) * Real.log (∫ x : Simplex (Fin q) × Simplex (Fin q),
          (potts q hb hb1).bond (.inr x.1) (.inr x.2) ^ m
          ∂(ν : Measure (Simplex (Fin q))).prod (ν : Measure (Simplex (Fin q)))) + ε =
      pottsFracUpper d q β m ν + ε := by
  rw [potts_vertex_log d hq hb hb1 hν hm hm1, potts_edge_log d hq hb hb1 hν hm hm1]
  rw [pottsFracUpper, pottsPhi_re d hq hb.le]
  exact scale_logs hm _ _ _ _ _ _

/-- Potts fractional-moment interpolation in the configuration model, in the normalization
of Eq. (33). This also holds for the two-spin model. -/
theorem potts_fractional_cm (d : ℕ) (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β < 1)
    {ν : ProbabilityMeasure (Simplex (Fin q))}
    (hν : ν ∈ CavityMessageDist (fun a => ((pottsKernel d q).π (β : ℂ) a).re))
    (hm : 0 < m) (hm1 : m < 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in admissibleFilter d,
      1 / (n : ℝ) * (∫ g, Real.log (pottsPartitionFnPairing g q (β : ℂ)).re ∂cmMeasure d n) ≤
        pottsFracUpper d q β m ν + ε := by
  have : NeZero q := ⟨by omega⟩
  have hV (a) : Continuous fun x => (potts q hb hb1).bond (.inl a) (.inr x) := by
    simp_rw [potts_row hq hb hb1 d]
    exact continuous_const.mul (continuous_finsetSum _ fun b _ =>
      continuous_const.mul (simplex_coord_cont b))
  have hE : Continuous fun x : Simplex (Fin q) × Simplex (Fin q) =>
      (potts q hb hb1).bond (.inr x.1) (.inr x.2) := by
    simp_rw [potts_edge hq hb hb1 d]
    exact continuous_const.mul (continuous_pottsEdge d q β)
  filter_upwards [(potts q hb hb1).upper hV hE (ν : Measure (Simplex (Fin q)))
    d hm hm1 hε] with n hn
  simp only [potts_partition] at hn
  exact hn.trans_eq (potts_normalization d hq hb hb1 hν hm hm1 ε)

end Interpolation

/-- **Lemma 4.25** (Ayre–Coja-Oghlan–Greenhill). Potts fractional-moment upper
bound on uniform simple regular graphs, also valid for `q = 2`. -/
theorem potts_fractional_moment_bound (d q : ℕ) (hd : 3 ≤ d) (hq : 2 ≤ q)
    (β : ℝ) (hb : 0 < β) (hb1 : β < 1) (ν : ProbabilityMeasure (Simplex (Fin q)))
    (hν : ν ∈ CavityMessageDist (fun a => ((pottsKernel d q).π (β : ℂ) a).re))
    (m : ℝ) (hm : 0 < m) (hm1 : m < 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in admissibleFilter d,
      1 / (n : ℝ) * (∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n) ≤
        pottsFracUpper d q β m ν + ε := by
  obtain ⟨c, hc, htail⟩ :=
    (regular_logz_concentration (d := d) (by omega) (q := q) (by omega) one_pos hb hb1.ne).2
  exact rrg_free_energy_upper hd
    (X := fun _ g => Real.log (pottsPartitionFnPairing g q (β : ℂ)).re)
    (fun _ _ hg => by rw [pottsPartitionFnPairing_eq_of_isSimplePairing hg]) hc htail
    (Interpolation.potts_fractional_cm d hq hb hb1 hν hm hm1) ε hε

end Papers.arxiv_2610_40510
