module

/-
Formalization of Lemma 4.29 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.ColorMarginal
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Two bounds on the coloring edge term

After tilting each copy of the message by its mass at a fixed color, the overlap
has mean `1/q` plus the squared distance of the corresponding second-moment row
from uniform. A supporting line gives the first bound. Keeping just the overlap
at that color and applying the product inequality gives the second.
-/

public section
namespace Papers.arxiv_2610_40510.ColorEntropy

open MeasureTheory Finset BetheVariation
open scoped Finset Papers.arxiv_2610_40510

variable {q : ℕ} {ν : Law q}

/-- Overlap of two probability vectors. -/
@[expose] noncomputable def overlap (w : Msg q × Msg q) : ℝ :=
  ∑ a, w.1.1 a * w.2.1 a

lemma overlap_bounds (w : Msg q × Msg q) : overlap w ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sum_nonneg fun i _ => mul_nonneg (w.1.2.1 i) (w.2.2.1 i),
    (sum_le_sum fun i _ => mul_le_of_le_one_right (w.1.2.1 i)
      (coord_le w.2 i)).trans_eq w.1.2.2⟩

lemma overlap_cts (q : ℕ) : Continuous (overlap (q := q)) :=
  continuous_finsetSum _ fun a _ =>
    ((coord_cts a).comp continuous_fst).mul ((coord_cts a).comp continuous_snd)

/-- Law of two independent copies of a message. -/
@[expose] noncomputable def pairs (ν : Law q) : Measure (Msg q × Msg q) :=
  (ν : Measure (Msg q)).prod (ν : Measure (Msg q))

lemma pairs_prob (ν : Law q) : IsProbabilityMeasure (pairs ν) := by unfold pairs; infer_instance

/-- Edge entropy attributed to one color under the product law. -/
@[expose] noncomputable def edge (ν : Law q) (a : Fin q) : ℝ :=
  (q : ℝ) ^ 2 * (∫ w, w.1.1 a * w.2.1 a * f (overlap w) ∂pairs ν) - f (1 / (q : ℝ))

private lemma int_weight (ν : Law q) (a : Fin q) (F : C(Msg q × Msg q, ℝ)) :
    Integrable (fun w => w.1.1 a * w.2.1 a * F w) (pairs ν) := by
  have := pairs_prob ν
  exact int_cts ((((coord_cts a).comp continuous_fst).mul
    ((coord_cts a).comp continuous_snd)).mul F.continuous)

private noncomputable def tilt (ν : Law q) (a : Fin q) :
    C(Msg q × Msg q, ℝ) →ₗ[ℝ] ℝ where
  toFun F := (q : ℝ) ^ 2 * ∫ w, w.1.1 a * w.2.1 a * F w ∂pairs ν
  map_add' F G := by
    simp only [ContinuousMap.add_apply, mul_add]
    rw [integral_add (int_weight ν a F) (int_weight ν a G), mul_add]
  map_smul' r F := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm (_ * _) r, integral_const_mul]
    ring

private lemma tilt_le {F G : C(Msg q × Msg q, ℝ)} (ν : Law q) (a : Fin q)
    (h : ∀ w, F w ≤ G w) : tilt ν a F ≤ tilt ν a G :=
  mul_le_mul_of_nonneg_left (integral_mono (int_weight ν a F) (int_weight ν a G)
    fun w => mul_le_mul_of_nonneg_left (h w) (mul_nonneg (w.1.2.1 a) (w.2.2.1 a))) (sq_nonneg _)

private noncomputable def tensor (u v : C(Msg q, ℝ)) : C(Msg q × Msg q, ℝ) :=
  ⟨fun w => u w.1 * v w.2,
    (u.continuous.comp continuous_fst).mul (v.continuous.comp continuous_snd)⟩

private noncomputable def single (ν : Law q) (a : Fin q) (u : C(Msg q, ℝ)) : ℝ :=
  q * ∫ x : Msg q, x.1 a * u x ∂(ν : Measure (Msg q))

private lemma tilt_tensor (ν : Law q) (a : Fin q) (u v : C(Msg q, ℝ)) :
    tilt ν a (tensor u v) = single ν a u * single ν a v := by
  change (q : ℝ) ^ 2 * (∫ w, w.1.1 a * w.2.1 a * (u w.1 * v w.2) ∂pairs ν) = _
  simp_rw [mul_mul_mul_comm (_ : ℝ) (_ : ℝ) (u _) (v _)]
  rw [pairs, integral_prod_mul (fun x : Msg q => x.1 a * u x) (fun x : Msg q => x.1 a * v x)]
  unfold single
  ring

private lemma single_one (hν : Balanced ν) (a : Fin q) : single ν a 1 = 1 := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := a.isLt; omega)
  simp only [single, ContinuousMap.one_apply, mul_one, mean_coord hν, mul_one_div_cancel hq0]

private lemma tilt_one (hν : Balanced ν) (a : Fin q) : tilt ν a 1 = 1 := by
  rw [show (1 : C(Msg q × Msg q, ℝ)) = tensor 1 1 by ext; simp [tensor],
    tilt_tensor, single_one hν, one_mul]

private noncomputable def dotMap (q : ℕ) : C(Msg q × Msg q, ℝ) :=
  ⟨overlap, overlap_cts q⟩

private noncomputable def edgeMap (q : ℕ) : C(Msg q × Msg q, ℝ) :=
  ⟨fun w => f (overlap w), cont_f.comp_continuous (overlap_cts q) overlap_bounds⟩

private lemma tilt_dot (hν : Balanced ν) (a : Fin q) :
    tilt ν a (dotMap q) = 1 / (q : ℝ) + spread ν a := by
  let X (b : Fin q) : C(Msg q, ℝ) := ⟨fun x => x.1 b, coord_cts b⟩
  have he : dotMap q = ∑ b, tensor (X b) (X b) := by
    ext w
    rw [ContinuousMap.sum_apply]
    rfl
  rw [he, map_sum, ← spread_eq hν a]
  refine sum_congr rfl fun b _ => ?_
  rw [tilt_tensor, sq]
  rfl

/-- The edge entropy controls every row separately, including small deviations. -/
lemma edge_ge_spread (hq : 2 ≤ q) (hν : Balanced ν) (a : Fin q) :
    spread ν a / 2 ≤ edge ν a := by
  have hb : 1 / (q : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨by positivity, (div_lt_one (by positivity : 0 < (q : ℝ))).mpr ?_⟩
    linarith [q_ge_two hq]
  obtain ⟨s, hs, hf⟩ := f_support hb
  let b := 1 / (q : ℝ)
  have h : tilt ν a (f b • 1 + s • (dotMap q - b • 1)) ≤ tilt ν a (edgeMap q) := by
    apply tilt_le
    intro w
    simpa only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      ContinuousMap.one_apply, smul_eq_mul, mul_one, dotMap, edgeMap, ContinuousMap.coe_mk, b]
      using hf _ (overlap_bounds w)
  simp only [map_add, map_smul, map_sub, tilt_dot hν, tilt_one hν, smul_eq_mul, mul_one, b] at h
  change spread ν a / 2 ≤ tilt ν a (edgeMap q) - f (1 / (q : ℝ))
  linarith only [h, mul_le_mul_of_nonneg_right hs (spread_bounds hν a).1]

private lemma prod_at_color (w : Msg q × Msg q) (a : Fin q) :
    f (w.1.1 a) + f (w.2.1 a) - 1 + (1 - w.1.1 a) * (1 - w.2.1 a) / 2 ≤ f (overlap w) := by
  have hx := w.1.2.1 a
  have hy := w.2.2.1 a
  refine (f_prod ⟨hx, coord_le w.1 a⟩ ⟨hy, coord_le w.2 a⟩).trans (f_mono
    ⟨mul_nonneg hx hy, (mul_le_of_le_one_right hx (coord_le w.2 a)).trans (coord_le w.1 a)⟩
    (overlap_bounds w) ?_)
  exact single_le_sum (f := fun b => w.1.1 b * w.2.1 b)
    (fun b _ => mul_nonneg (w.1.2.1 b) (w.2.2.1 b)) (mem_univ a)

/-- Near a deterministic coordinate the leading entropy terms cancel. The fourth
power of the root mean square deficit is retained in this comparison. -/
lemma edge_ge_theta (hq : 2 ≤ q) (hν : Balanced ν) (a : Fin q) :
    2 * theta ν a - H q + z ν a ^ 4 / 2 ≤ edge ν a := by
  let u : C(Msg q, ℝ) := ⟨fun x => f (x.1 a), cont_f.comp_continuous (coord_cts a)
    (fun x => ⟨x.2.1 a, coord_le x a⟩)⟩
  let v : C(Msg q, ℝ) := ⟨fun x => 1 - x.1 a, continuous_const.sub (coord_cts a)⟩
  have hu : single ν a u = theta ν a + f (1 / (q : ℝ)) := by
    simp only [single, u, ContinuousMap.coe_mk, mul_f, theta, sub_add_cancel]
  have hv : single ν a v = z ν a ^ 2 := coord_deficit hν a
  have h : tilt ν a (tensor u 1 + tensor 1 u - 1 + (1 / 2 : ℝ) • tensor v v) ≤
      tilt ν a (edgeMap q) := by
    apply tilt_le
    intro w
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      ContinuousMap.one_apply, smul_eq_mul, tensor, ContinuousMap.coe_mk, mul_one, one_mul,
      edgeMap, u, v]
    linarith only [prod_at_color w a]
  simp only [map_add, map_smul, map_sub, tilt_tensor, hu, hv, single_one hν, tilt_one hν,
    smul_eq_mul, mul_one, one_mul, f_base hq] at h
  change _ ≤ tilt ν a (edgeMap q) - f (1 / (q : ℝ))
  rw [f_base hq]
  linarith only [h]

end Papers.arxiv_2610_40510.ColorEntropy
