module

/-
Formalization of Lemma 4.12 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.PottsSwitchAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correlations, color counts and the log partition function

Under geometric replica symmetry, two random tails have nearly independent colors.
The total unnormalized mass where both tails have a specified common color is
unchanged by a switch. Comparing the corresponding probabilities therefore controls
the change in the log partition function.
-/

public section
namespace Papers.arxiv_2610_40510.PottsEntropy

open Finset Filter Topology
open scoped Finset Papers.arxiv_2610_40510

variable {q n d : ℕ} {β : ℝ} {g : RegPairing d n}

lemma small_const (d : ℕ) (C : ℝ) :
    Tendsto (fun n : ℕ => C / (n : ℝ)) (admissibleFilter d) (𝓝 0) :=
  (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mono_left inf_le_left

lemma small_stub (hd : 1 ≤ d) (C : ℝ) :
    Tendsto (fun n : ℕ => C / ((d * n : ℕ) : ℝ)) (admissibleFilter d) (𝓝 0) :=
  (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
    ((Filter.tendsto_atTop_atTop).mpr fun b => ⟨b, fun n hn => by nlinarith⟩))).mono_left
      inf_le_left

lemma prob_pmf (hq : 2 ≤ q) (hb : 0 < β) (g : RegPairing d n) : IsSpinPMF (prob q β g) :=
  ⟨fun σ => (prob_pos hq hb g σ).le, prob_sum hq hb g⟩

private noncomputable def tv (q : ℕ) (β : ℝ) (g : RegPairing d n) (u v : Fin n) : ℝ :=
  pairCorrelationTV (prob q β g) u v

private lemma tv_nonneg (q : ℕ) (β : ℝ) (g : RegPairing d n) (u v : Fin n) :
    0 ≤ tv q β g u v := by
  unfold tv pairCorrelationTV tvDist
  exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)

private noncomputable def fullTV (q : ℕ) (β : ℝ) (g : RegPairing d n) : ℝ :=
  (∑ u, ∑ v, tv q β g u v) / (n : ℝ) ^ 2

private lemma fullTV_limit (hq : 2 ≤ q) (hb : 0 < β)
    (hrs : IsReplicaSymmetric (pottsKernel d q) d β) :
    Tendsto (fun n => mean (d := d) (n := n) (fullTV q β)) (admissibleFilter d) (𝓝 0) := by
  have ht : Tendsto (fun n => 2 * avgPairTV (pottsKernel d q) d n β + 1 / (n : ℝ))
      (admissibleFilter d) (𝓝 0) := by simpa using (hrs.2.const_mul 2).add (small_const d 1)
  refine squeeze_zero' (Eventually.of_forall fun n => mean_nonneg (fun m _ =>
    div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => tv_nonneg _ _ _ _ _)
      (sq_nonneg _))) ?_ ht
  filter_upwards [Eventually.filter_mono inf_le_left (eventually_ge_atTop 1)] with n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let T (m : RegPairing d n) := avgPairTVOf
    (gibbsProb (pottsKernel d q) (SimpleGraph.pairingToSimpleGraph m) β)
  have heq : avgPairTV (pottsKernel d q) d n β = mean T := by
    rw [avgPairTV_eq_integral_avgPairTVOf, integral_rrgMeasure_eq_avg_simplePairings]; rfl
  rw [heq, ← mean_scale]
  refine le_trans ?_ (add_le_add le_rfl (mean_const (d := d) (n := n) (by positivity)))
  rw [← mean_add]
  refine mean_mono fun m hm => ?_
  have hv := sum_pairCorrelationTV_le hn (prob_pmf hq hb m)
  unfold T fullTV tv
  rw [← prob_eq_gibbs hq hb hm]
  refine (div_le_div_of_nonneg_right hv (sq_nonneg _)).trans_eq ?_
  field_simp

private lemma uniform_first (hq : 2 ≤ q) (hb : 0 < β)
    (hg : SimpleGraph.IsSimplePairing g) (u : Fin n) (a : Fin q) :
    marginal1 (prob q β g) u a = 1 / (q : ℝ) := by
  rw [prob_eq_gibbs hq hb hg, marginal1_gibbsProb_potts _ (by omega)]

private lemma abs_entry {α : Type} [Fintype α] (f : α → ℝ) (p : α) :
    |f p| ≤ ∑ z, |f z| :=
  Finset.single_le_sum (f := fun z => |f z|) (fun _ _ => abs_nonneg _) (mem_univ p)

private lemma diagonal_error (hq : 2 ≤ q) (hb : 0 < β)
    (hg : SimpleGraph.IsSimplePairing g) (u v : Fin n) (a : Fin q) :
    |marginal2 (prob q β g) u v a a - 1 / (q : ℝ) ^ 2| ≤ 2 * tv q β g u v := by
  let ν := prob q β g
  have h : 2 * tv q β g u v = ∑ p : Fin q × Fin q, |spinCov ν (u, p.1) (v, p.2)| := by
    simp only [ν, tv, pairCorrelationTV, tvDist, spinCov]; ring
  rw [h, show 1 / (q : ℝ) ^ 2 = marginal1 ν u a * marginal1 ν v a by
    rw [uniform_first hq hb hg, uniform_first hq hb hg]; ring]
  change |spinCov ν (u, a) (v, a)| ≤ _
  exact abs_entry (fun p : Fin q × Fin q => spinCov ν (u, p.1) (v, p.2)) (a, a)

/-- Squared distance of the empirical color distribution from the uniform law. -/
@[expose] noncomputable def imbalance (ρ : Fin q → ℝ) : ℝ :=
  ∑ a, (ρ a - 1 / (q : ℝ)) ^ 2

private lemma variance_le (hn : 1 ≤ n) (hq : 2 ≤ q) (hb : 0 < β)
    (hg : SimpleGraph.IsSimplePairing g) (a : Fin q) :
    ∑ σ, prob q β g σ *
      ((vertexSpinCount σ a : ℝ) / (n : ℝ) - 1 / (q : ℝ)) ^ 2 ≤ 2 * fullTV q β g := by
  let ν := prob q β g
  let X (σ : Fin n → Fin q) (u : Fin n) := (if σ u = a then (1 : ℝ) else 0) - 1 / (q : ℝ)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he (σ : Fin n → Fin q) :
      ν σ * ((vertexSpinCount σ a : ℝ) / (n : ℝ) - 1 / (q : ℝ)) ^ 2 =
        (∑ p : Fin n × Fin n, ν σ * X σ p.1 * X σ p.2) / (n : ℝ) ^ 2 := by
    have hs : ∑ u, X σ u = (vertexSpinCount σ a : ℝ) - (n : ℝ) * (1 / (q : ℝ)) := by
      simp only [X, sum_sub_distrib, vertexSpinCount, card_filter, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Fintype.sum_prod_type]
    simp only [← sum_mul, ← mul_sum, hs]
    field_simp
  change ∑ σ, ν σ * _ ≤ _
  simp_rw [he, ← sum_div]
  rw [sum_comm, fullTV, ← mul_div_assoc]
  conv_rhs => rw [← Fintype.sum_prod_type', mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun p _ => ?_) (sq_nonneg _)
  have hc := spinCov_eq_expect (prob_pmf hq hb g) (p.1, a) (p.2, a)
  simp only [uniform_first hq hb hg] at hc
  rw [← show spinCov ν (p.1, a) (p.2, a) = ∑ σ, ν σ * X σ p.1 * X σ p.2 from hc]
  simp only [ν, spinCov, uniform_first hq hb hg, ← sq, div_pow, one_pow]
  exact (le_abs_self _).trans (diagonal_error hq hb hg p.1 p.2 a)

lemma imbalance_limit (hq : 2 ≤ q) (hb : 0 < β)
    (hrs : IsReplicaSymmetric (pottsKernel d q) d β) :
    Tendsto (fun n => mean (d := d) (n := n) fun g => ∑ σ, prob q β g σ *
      imbalance (profileVertexDensity n q (vertexSpinCount σ))) (admissibleFilter d) (𝓝 0) := by
  have ht := (fullTV_limit hq hb hrs).const_mul ((q : ℝ) * 2)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun n => mean_nonneg (fun g _ =>
    sum_nonneg fun σ _ => mul_nonneg (prob_pos hq hb g σ).le
      (sum_nonneg fun _ _ => sq_nonneg _))) ?_ ht
  filter_upwards [Eventually.filter_mono inf_le_left (eventually_ge_atTop 1)] with n hn
  rw [← mean_scale]
  refine mean_mono fun g hg => ?_
  simp only [imbalance, profileVertexDensity, mul_sum]
  rw [sum_comm]
  refine (sum_le_sum fun a _ => variance_le hn hq hb hg a).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]


private lemma log_bound {X Y p r u T W b : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (hu : 0 < u) (hb : 0 < b) (hb1 : b ≤ 1) (hxy : X * b ≤ Y) (he : X * p = Y * r)
    (hp : |p - u| ≤ 2 * T) (hr : |r - u| ≤ 2 * W) :
    Real.log X - Real.log Y ≤ 2 / (u * b) * (T + W) := by
  have hl := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at hl
  refine hl.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hu hb)]
  have h1 : X / Y * b ≤ 1 := by rw [div_mul_eq_mul_div, div_le_iff₀ hy, one_mul]; exact hxy
  have h2 : X / Y * p = r := by rw [div_mul_eq_mul_div, div_eq_iff hy.ne', he, mul_comm]
  have hp' : X / Y * b * (u - p) ≤ 2 * T := by
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity : 0 ≤ X / Y * b)).trans ?_
    rw [abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans hp
  have hr' : b * (r - u) ≤ 2 * W :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hb.le).trans
      ((mul_le_of_le_one_left (abs_nonneg _) hb1).trans hr)
  linarith only [hp', hr', congrArg (b * ·) h2]

private lemma switch_same_mass (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β ≤ 1)
    (hg : SimpleGraph.IsPairing g) (i j : RegHalfEdge d n) (a : Fin q) :
    Z q β (switchPairing g i j) * marginal2 (prob q β (switchPairing g i j)) i.1 j.1 a a =
      Z q β g * marginal2 (prob q β g) i.1 j.1 a a := by
  simp only [marginal2, mul_sum, prob, mul_div_cancel₀ _ (Z_pos hq hb _).ne']
  exact sum_congr rfl fun σ hσ =>
    switch_weight_same hb hb1 hg ((mem_filter.mp hσ).2.1.trans (mem_filter.mp hσ).2.2.symm)

private lemma switch_pair_bound (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β ≤ 1)
    (hg : SimpleGraph.IsSimplePairing g) {i j : RegHalfEdge d n}
    (hs : SimpleGraph.IsSimplePairing (switchPairing g i j)) :
    |Real.log (Z q β g) - Real.log (Z q β (switchPairing g i j))| ≤
      2 / (1 / (q : ℝ) ^ 2 * (β * β)) *
        (tv q β g i.1 j.1 + tv q β (switchPairing g i j) i.1 j.1) := by
  let a : Fin q := ⟨0, by omega⟩
  have h1 := (mul_le_of_le_one_right hb.le hb1).trans hb1
  have he := switch_same_mass hq hb hb1 hg.1 i j a
  have hl := switch_Z_lower q hb hb1 hs.1 i j
  rw [switchPairing_involutive] at hl
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · exact log_bound (Z_pos hq hb _) (Z_pos hq hb _) (by positivity) (mul_pos hb hb) h1 hl
      he.symm (diagonal_error hq hb hg _ _ a) (diagonal_error hq hb hs _ _ a)
  · rw [add_comm]
    exact log_bound (Z_pos hq hb _) (Z_pos hq hb _) (by positivity) (mul_pos hb hb) h1
      (switch_Z_lower q hb hb1 hg.1 i j) he
      (diagonal_error hq hb hs _ _ a) (diagonal_error hq hb hg _ _ a)

private lemma stub_mean_lift (hd : 1 ≤ d) (F : Fin n → Fin n → ℝ) (r : ℝ) :
    stubMean (fun i j : RegHalfEdge d n => r * F i.1 j.1) =
      r * ((∑ u, ∑ v, F u v) / (n : ℝ) ^ 2) := by
  have h (H : Fin n → ℝ) : ∑ i : RegHalfEdge d n, H i.1 = (d : ℝ) * ∑ u, H u := by
    simp only [Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
  rw [stubMean]
  simp only [← mul_sum, h, Nat.cast_mul, mul_pow]
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  by_cases hn : n = 0
  · simp [hn]
  field_simp
  rw [h (fun u => ∑ v, F u v)]; ring

/-- Expected absolute log-partition increment over all ordered stub pairs. -/
@[expose] noncomputable def avgLogChange (d n q : ℕ) (β : ℝ) : ℝ :=
  mean fun g : RegPairing d n => switchVariation (Z q β) g / (((d * n : ℕ) : ℝ) ^ 2)

lemma avgLogChange_nonneg (d n q : ℕ) (β : ℝ) : 0 ≤ avgLogChange d n q β :=
  mean_nonneg fun _ _ => div_nonneg
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (sq_nonneg _)

/-- Geometric replica symmetry implies negligible average change in log partition
function under a two-edge switch. -/
theorem avgLogChange_limit (hd : 1 ≤ d) (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β ≤ 1)
    (hrs : IsReplicaSymmetric (pottsKernel d q) d β) :
    Tendsto (fun n => avgLogChange d n q β) (admissibleFilter d) (𝓝 0) := by
  let C := 2 / (1 / (q : ℝ) ^ 2 * (β * β))
  let L := -2 * Real.log β
  have hL : 0 ≤ L := mul_nonneg_of_nonpos_of_nonpos (by norm_num)
    (Real.log_nonpos hb.le hb1)
  have ht := ((fullTV_limit hq hb hrs).const_mul (2 * C)).add
    (small_stub hd ((badCount d : ℝ) * L))
  rw [mul_zero, add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun n => avgLogChange_nonneg d n q β) ?_ ht
  filter_upwards [Eventually.filter_mono inf_le_left (eventually_ge_atTop 1)] with n hn
  let A (m : RegPairing d n) (i j : RegHalfEdge d n) :=
    |Real.log (Z q β m) - Real.log (Z q β (switchPairing m i j))|
  let H (m : RegPairing d n) (i j : RegHalfEdge d n) := 2 * C * tv q β m i.1 j.1
  have he (m : RegPairing d n) : stubMean (H m) = 2 * C * fullTV q β m :=
    stub_mean_lift hd (tv q β m) (2 * C)
  rw [← mean_scale, ← show (fun m : RegPairing d n => stubMean (H m)) =
    (fun m => 2 * C * fullTV q β m) from funext he]
  refine switch_average hd hn A H hL ?_ ?_
  · intro m hm i j hs _
    have h := switch_pair_bound hq hb hb1 hm hs
    unfold A H C
    rw [switchPairing_involutive, abs_sub_comm (Real.log (Z q β (switchPairing m i j)))]
    linarith only [h]
  · intro m hm i j
    exact (logZ_switch hq hb hb1 hm.1 i j).trans
      (le_add_of_nonneg_left (mul_nonneg (by unfold C; positivity) (tv_nonneg _ _ _ _ _)))

end Papers.arxiv_2610_40510.PottsEntropy
