module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.RevealedEntropyCoupling

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Edge-Insertion Increment and Binomial Smoothing Reindexing (Appendix E.3, Step 2(a))

Formalization of Step 2(a) and the binomial central-window reindexing of Appendix E.3 of
Chen–Wang–Zhang, *Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking
Threshold* (arXiv:2610.40510v2):

1. Polynomial reweighting bounds around `χ = π` for edge insertion, loop-free vertex addition,
   and self-loop vertex addition (`edge_reweight_profile_bound`, `vertex_reweight_profile_bound`,
   `loop_reweight_profile_bound`).
2. Step 2(a) edge-insertion first-moment ratio and free-energy increment
   (`edge_insertion_ratio_and_increment`).
3. Binomial central window (`binomWindow`), smoothed free energy (`smoothedFreeEnergy`),
   Hoeffding tail (`binom_abs_sub_tail_le`), admissibility (`binom_window_admissible`), and
   binomial reindexing shifts (`binom_reindex_shift_add`, `binom_reindex_shift_sub`,
   Eq. `eq:rsb-binomial-reindex`).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset Nat ProbabilityTheory

section EdgeReweightingAndIncrement

private lemma abs_one_add_pow_sub_one_sub_mul_le (l : ℕ) {x B : ℝ} (hB : 0 ≤ B) (hx : |x| ≤ B) :
    |(1 + x) ^ l - 1 - (l : ℝ) * x| ≤ (l : ℝ) ^ 2 * (1 + B) ^ l * x ^ 2 := by
  induction l with
  | zero => simp
  | succ l ih =>
    have halg : (1 + x) ^ (l + 1) - 1 - ((l + 1 : ℕ) : ℝ) * x =
        (1 + x) * ((1 + x) ^ l - 1 - (l : ℝ) * x) + (l : ℝ) * x ^ 2 := by
      rw [pow_succ', Nat.cast_add, Nat.cast_one]; ring
    have h1x : |1 + x| ≤ 1 + B := by
      calc |1 + x| ≤ |1| + |x| := abs_add_le 1 x
        _ = 1 + |x| := by simp
        _ ≤ 1 + B := by linarith
    have h1B_ge1 : (1 : ℝ) ≤ 1 + B := by linarith
    have hpow_ge1 : (1 : ℝ) ≤ (1 + B) ^ (l + 1) := one_le_pow₀ h1B_ge1
    rw [halg]
    calc |(1 + x) * ((1 + x) ^ l - 1 - (l : ℝ) * x) + (l : ℝ) * x ^ 2|
        ≤ |(1 + x) * ((1 + x) ^ l - 1 - (l : ℝ) * x)| + |(l : ℝ) * x ^ 2| := abs_add_le _ _
      _ = |1 + x| * |(1 + x) ^ l - 1 - (l : ℝ) * x| + (l : ℝ) * x ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (l : ℝ) * x ^ 2)]
      _ ≤ (1 + B) * ((l : ℝ) ^ 2 * (1 + B) ^ l * x ^ 2) + (l : ℝ) * x ^ 2 :=
          add_le_add (mul_le_mul h1x ih (abs_nonneg _) (by positivity)) le_rfl
      _ = (l : ℝ) ^ 2 * (1 + B) ^ (l + 1) * x ^ 2 + (l : ℝ) * x ^ 2 := by rw [pow_succ']; ring
      _ ≤ (l : ℝ) ^ 2 * (1 + B) ^ (l + 1) * x ^ 2 + (l : ℝ) * (1 + B) ^ (l + 1) * x ^ 2 := by
          gcongr; nlinarith
      _ ≤ ((l + 1 : ℕ) : ℝ) ^ 2 * (1 + B) ^ (l + 1) * x ^ 2 := by
          have hl_nn : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
          have hp_nn : 0 ≤ (1 + B) ^ (l + 1) * x ^ 2 := by positivity
          have hcoef : (l : ℝ) ^ 2 + (l : ℝ) ≤ ((l + 1 : ℕ) : ℝ) ^ 2 := by
            push_cast; nlinarith
          nlinarith

private lemma abs_one_add_pow_sub_one_le (l : ℕ) {x B : ℝ} (hB : 0 ≤ B) (hx : |x| ≤ B) :
    |(1 + x) ^ l - 1| ≤ (l : ℝ) * (1 + B) ^ l * |x| := by
  induction l with
  | zero => simp
  | succ l ih =>
    have halg : (1 + x) ^ (l + 1) - 1 = (1 + x) * ((1 + x) ^ l - 1) + x := by
      rw [pow_succ']; ring
    have h1x : |1 + x| ≤ 1 + B := by
      calc |1 + x| ≤ |1| + |x| := abs_add_le 1 x
        _ = 1 + |x| := by simp
        _ ≤ 1 + B := by linarith
    have hpow_ge1 : (1 : ℝ) ≤ (1 + B) ^ (l + 1) := one_le_pow₀ (by linarith)
    rw [halg]
    calc |(1 + x) * ((1 + x) ^ l - 1) + x|
        ≤ |1 + x| * |(1 + x) ^ l - 1| + |x| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
      _ ≤ (1 + B) * ((l : ℝ) * (1 + B) ^ l * |x|) + |x| :=
          add_le_add (mul_le_mul h1x ih (abs_nonneg _) (by positivity)) le_rfl
      _ = (l : ℝ) * (1 + B) ^ (l + 1) * |x| + 1 * |x| := by rw [pow_succ']; ring
      _ ≤ (l : ℝ) * (1 + B) ^ (l + 1) * |x| + (1 + B) ^ (l + 1) * |x| := by gcongr
      _ = ((l + 1 : ℕ) : ℝ) * (1 + B) ^ (l + 1) * |x| := by push_cast; ring

private lemma unmatched_count_ge {d n j : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (h2j_le : (2 * (j : ℝ)) / ((d * n : ℕ) : ℝ) ≤ 1 - θ₀) (hj2 : 2 * j ≤ d * n) :
    θ₀ * (n : ℝ) ≤ ((d * n - 2 * j : ℕ) : ℝ) := by
  have hdn_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd hn)
  have h1 : 2 * (j : ℝ) ≤ (1 - θ₀) * ((d * n : ℕ) : ℝ) := (div_le_iff₀ hdn_pos).mp h2j_le
  have h2 : ((d * n - 2 * j : ℕ) : ℝ) = ((d * n : ℕ) : ℝ) - 2 * (j : ℝ) := by
    rw [Nat.cast_sub hj2]; push_cast; ring
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdn : ((d * n : ℕ) : ℝ) = (d : ℝ) * (n : ℝ) := Nat.cast_mul d n
  nlinarith

private lemma vertexWeight_iid_avg_eq {d n j k l : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t : ℝ} {g : RegPairing d n} (_hg : IsPartialPairingJ g j)
    (hU_pos : (0 : ℝ) < ((d * n - 2 * j : ℕ) : ℝ)) (σ : Fin n → Ω) :
    let U : ℕ := d * n - 2 * j
    let χ : Ω → ℝ := fun a => ((intProfileOf g σ).uCount a : ℝ) / (U : ℝ)
    let All := Finset.univ.filter fun e : Fin l → RegHalfEdge d n =>
      ∀ i, e i ∈ unmatchedHalfEdges g
    ((U : ℝ) ^ l)⁻¹ *
        ∑ e ∈ All, ∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t k l σ e a =
      ∑ a : Ω, (bk.π (t : ℂ) a).re * ((bk.M (t : ℂ) a a).re) ^ k *
        (∑ b : Ω, (bk.M (t : ℂ) a b).re * χ b) ^ l := by
  intro U χ All
  have hU_ne : (U : ℝ) ≠ 0 := hU_pos.ne'
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hpull : ((U : ℝ) ^ l)⁻¹ * ∑ e ∈ All, (bk.π (t : ℂ) a).re * vertexWeight bk t k l σ e a =
      (bk.π (t : ℂ) a).re * ((bk.M (t : ℂ) a a).re) ^ k *
        (((U : ℝ) ^ l)⁻¹ * ∑ e ∈ All, ∏ i : Fin l, (bk.M (t : ℂ) a (σ (e i).1)).re) := by
    simp only [vertexWeight, ← mul_assoc, ← Finset.mul_sum]; ring
  rw [hpull]
  congr 1
  have hprod_sum : ∑ e ∈ All, ∏ i : Fin l, (bk.M (t : ℂ) a (σ (e i).1)).re =
      (∑ x ∈ unmatchedHalfEdges g, (bk.M (t : ℂ) a (σ x.1)).re) ^ l := by
    have h1 := Fintype.prod_sum
      (fun (_ : Fin l) (x : {x : RegHalfEdge d n // x ∈ unmatchedHalfEdges g}) =>
        (bk.M (t : ℂ) a (σ x.1.1)).re)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_coe_sort (unmatchedHalfEdges g) (fun x => (bk.M (t : ℂ) a (σ x.1)).re)] at h1
    rw [h1]
    exact Finset.sum_bij (fun e he i => ⟨e i, (Finset.mem_filter.mp he).2 i⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun e₁ _ e₂ _ h => funext fun i => congrArg Subtype.val (congrFun h i))
      (fun f _ => ⟨fun i => (f i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (f i).2⟩,
        funext fun _ => Subtype.ext rfl⟩)
      (fun _ _ => rfl)
  have hinner : ∑ x ∈ unmatchedHalfEdges g, (bk.M (t : ℂ) a (σ x.1)).re =
      (U : ℝ) * ∑ b : Ω, (bk.M (t : ℂ) a b).re * χ b := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : RegHalfEdge d n => σ x.1)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hfib_card : #((unmatchedHalfEdges g).filter fun x => σ x.1 = b) =
        (intProfileOf g σ).uCount b := congrArg Finset.card (by
      ext x; simp [unmatchedHalfEdges])
    rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2],
      Finset.sum_const, nsmul_eq_mul, hfib_card]
    dsimp only [χ]; field_simp [hU_ne]
  rw [hprod_sum, hinner, mul_pow, inv_mul_cancel_left₀ (pow_pos hU_pos l).ne']

/-- Edge reweighting profile bound: for `g ∈ P(j)` with `2 j / (d n) ≤ 1 - θ₀` and `2 ≤ d n - 2 j`,
`|(#Inj)⁻¹ ∑_{e ∈ Inj} M(σ (e 0).1, σ (e 1).1) - 1| ≤ C_e * (D² + 1 / n)`. -/
theorem edge_reweight_profile_bound {d n j : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {bk : BetheKernel Ω} {t θ₀ : ℝ}
    (hk : SafeBetheKernel bk t) (hθ₀ : 0 < θ₀)
    (h2j_le : (2 * (j : ℝ)) / ((d * n : ℕ) : ℝ) ≤ 1 - θ₀) (hU2 : 2 ≤ d * n - 2 * j)
    {g : RegPairing d n} (hg : IsPartialPairingJ g j) (σ : Fin n → Ω) :
    let D := profileL1Dist (profileOf g σ) (profileCenter d n j bk t)
    |(#(unmatchedTuples g 2) : ℝ)⁻¹ *
        ∑ e ∈ unmatchedTuples g 2, (bk.M (t : ℂ) (σ (e 0).1) (σ (e 1).1)).re - 1| ≤
      (kernelMax bk t / θ₀ ^ 2 + 8 * kernelMax bk t / θ₀) * (D ^ 2 + 1 / (n : ℝ)) := by
  intro D
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hMmax_nn : 0 ≤ kernelMax bk t := (one_le_kernelMax hk).trans' zero_le_one
  have hj2 : 2 * j < d * n := by omega
  set U : ℕ := d * n - 2 * j
  have hU_card : #(unmatchedHalfEdges g) = U := card_unmatchedHalfEdges hg
  have hU_ge : θ₀ * (n : ℝ) ≤ (U : ℝ) := unmatched_count_ge hd hn hθ₀ h2j_le hj2.le
  have hU_pos : (0 : ℝ) < (U : ℝ) := lt_of_lt_of_le (mul_pos hθ₀ hn_pos) hU_ge
  let All := Finset.univ.filter fun e : Fin 2 → RegHalfEdge d n => ∀ i, e i ∈ unmatchedHalfEdges g
  have hwo := abs_inj_tuples_avg_sub_iid_le (unmatchedHalfEdges g) 2
    (by rw [hU_card]; omega) (by rw [hU_card]; omega)
    (F := fun e => (bk.M (t : ℂ) (σ (e 0).1) (σ (e 1).1)).re)
    (B := kernelMax bk t) hMmax_nn (fun e _ => by
      rw [abs_of_nonneg (hk.M_nonneg _ _)]; exact M_re_le_kernelMax hk _ _)
  rw [hU_card] at hwo
  let χ : Ω → ℝ := fun a => ((intProfileOf g σ).uCount a : ℝ) / (U : ℝ)
  have ⟨hχ_nn, hχ_sum, hχ_l1⟩ := unmatched_spin_marginal_l1_le (bk := bk) (t := t) hn hj2 hg σ
  have hΔ_le : ∑ a : Ω, |χ a - (bk.π (t : ℂ) a).re| ≤ D / θ₀ := by
    have hUn : θ₀ ≤ (U : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hU_ge
    have hΔ_nn : 0 ≤ ∑ a : Ω, |χ a - (bk.π (t : ℂ) a).re| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [le_div_iff₀ hθ₀, mul_comm]
    exact (mul_le_mul_of_nonneg_right hUn hΔ_nn).trans hχ_l1
  have hiid_eq : ((U : ℝ) ^ 2)⁻¹ * ∑ e ∈ All, (bk.M (t : ℂ) (σ (e 0).1) (σ (e 1).1)).re =
      ∑ a : Ω, ∑ b : Ω, χ a * χ b * (bk.M (t : ℂ) a b).re := by
    have hsum_all : ∑ e ∈ All, (bk.M (t : ℂ) (σ (e 0).1) (σ (e 1).1)).re =
        ∑ a : Ω, ∑ b : Ω, ((intProfileOf g σ).uCount a : ℝ) *
          ((intProfileOf g σ).uCount b : ℝ) * (bk.M (t : ℂ) a b).re := by
      have hprod : ∑ e ∈ All, (bk.M (t : ℂ) (σ (e 0).1) (σ (e 1).1)).re =
          ∑ x ∈ unmatchedHalfEdges g, ∑ y ∈ unmatchedHalfEdges g,
            (bk.M (t : ℂ) (σ x.1) (σ y.1)).re := by
        rw [← Finset.sum_product']
        exact Finset.sum_bij (fun e _ => (e 0, e 1))
          (fun e he => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp he).2 0,
            (Finset.mem_filter.mp he).2 1⟩)
          (fun e₁ _ e₂ _ h => funext fun i => by
            rcases Prod.mk.inj h with ⟨h0, h1⟩; fin_cases i <;> assumption)
          (fun p hp => ⟨![p.1, p.2], Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
            fin_cases i <;> [exact (Finset.mem_product.mp hp).1;
              exact (Finset.mem_product.mp hp).2]⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hprod]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : RegHalfEdge d n => σ x.1)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm, ← Finset.sum_fiberwise_of_maps_to
        (g := fun y : RegHalfEdge d n => σ y.1) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hfib_card : ∀ c : Ω, #((unmatchedHalfEdges g).filter fun x => σ x.1 = c) =
          (intProfileOf g σ).uCount c := fun c => congrArg Finset.card (by
        ext x; simp [unmatchedHalfEdges])
      rw [Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun x hx => by
          rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2],
        Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul,
        hfib_card a, hfib_card b]
      ring
    rw [hsum_all, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [χ]; field_simp [hU_pos.ne']
  have hpoly : |∑ a : Ω, ∑ b : Ω, χ a * χ b * (bk.M (t : ℂ) a b).re - 1| ≤
      kernelMax bk t * (D / θ₀) ^ 2 := by
    let δ : Ω → ℝ := fun a => χ a - (bk.π (t : ℂ) a).re
    have hχ_sum' : ∑ a : Ω, χ a = 1 := hχ_sum
    have hδ_sum : ∑ a : Ω, δ a = 0 := by
      simp only [δ, Finset.sum_sub_distrib, hχ_sum', hk.π_sum, sub_self]
    have hexp : ∑ a : Ω, ∑ b : Ω, χ a * χ b * (bk.M (t : ℂ) a b).re - 1 =
        ∑ a : Ω, ∑ b : Ω, δ a * δ b * (bk.M (t : ℂ) a b).re := by
      have h1 : ∑ a : Ω, ∑ b : Ω, (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re *
          (bk.M (t : ℂ) a b).re = 1 := by
        calc ∑ a : Ω, ∑ b : Ω, (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re * (bk.M (t : ℂ) a b).re
            = ∑ a : Ω, (bk.π (t : ℂ) a).re *
                ∑ b : Ω, (bk.M (t : ℂ) a b).re * (bk.π (t : ℂ) b).re :=
              Finset.sum_congr rfl fun a _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
          _ = 1 := by simp_rw [hk.M_row_sum, mul_one]; exact hk.π_sum
      have h2 : ∑ a : Ω, ∑ b : Ω, δ a * (bk.π (t : ℂ) b).re * (bk.M (t : ℂ) a b).re = 0 := by
        calc ∑ a : Ω, ∑ b : Ω, δ a * (bk.π (t : ℂ) b).re * (bk.M (t : ℂ) a b).re
            = ∑ a : Ω, δ a * ∑ b : Ω, (bk.M (t : ℂ) a b).re * (bk.π (t : ℂ) b).re :=
              Finset.sum_congr rfl fun a _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
          _ = 0 := by simp_rw [hk.M_row_sum, mul_one]; exact hδ_sum
      have h3 : ∑ a : Ω, ∑ b : Ω, (bk.π (t : ℂ) a).re * δ b * (bk.M (t : ℂ) a b).re = 0 := by
        rw [Finset.sum_comm]
        calc ∑ b : Ω, ∑ a : Ω, (bk.π (t : ℂ) a).re * δ b * (bk.M (t : ℂ) a b).re
            = ∑ b : Ω, δ b * ∑ a : Ω, (bk.M (t : ℂ) b a).re * (bk.π (t : ℂ) a).re :=
              Finset.sum_congr rfl fun b _ => by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun a _ => by rw [hk.M_symm b a]; ring
          _ = 0 := by simp_rw [hk.M_row_sum, mul_one]; exact hδ_sum
      have hsplit : ∑ a : Ω, ∑ b : Ω, χ a * χ b * (bk.M (t : ℂ) a b).re =
          (∑ a : Ω, ∑ b : Ω, (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re * (bk.M (t : ℂ) a b).re) +
          (∑ a : Ω, ∑ b : Ω, δ a * (bk.π (t : ℂ) b).re * (bk.M (t : ℂ) a b).re) +
          (∑ a : Ω, ∑ b : Ω, (bk.π (t : ℂ) a).re * δ b * (bk.M (t : ℂ) a b).re) +
          (∑ a : Ω, ∑ b : Ω, δ a * δ b * (bk.M (t : ℂ) a b).re) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          dsimp only [δ]; ring
      rw [hsplit, h1, h2, h3]; ring
    rw [hexp]
    calc |∑ a : Ω, ∑ b : Ω, δ a * δ b * (bk.M (t : ℂ) a b).re|
        ≤ ∑ a : Ω, ∑ b : Ω, |δ a| * |δ b| * kernelMax bk t :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => by
              rw [abs_mul, abs_mul, abs_of_nonneg (hk.M_nonneg a b)]
              exact mul_le_mul_of_nonneg_left (M_re_le_kernelMax hk a b)
                (mul_nonneg (abs_nonneg _) (abs_nonneg _))))
      _ = kernelMax bk t * (∑ a : Ω, |δ a|) ^ 2 := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]; ring
      _ ≤ kernelMax bk t * (D / θ₀) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hMmax_nn
          exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hΔ_le 2
  have hwo_le : 2 * kernelMax bk t * ((2 : ℝ) ^ 2 / (U : ℝ)) ≤
      (8 * kernelMax bk t / θ₀) * (1 / (n : ℝ)) := by
    have hinv : 1 / (U : ℝ) ≤ 1 / (θ₀ * (n : ℝ)) :=
      one_div_le_one_div_of_le (mul_pos hθ₀ hn_pos) hU_ge
    have hrew : 2 * kernelMax bk t * ((2 : ℝ) ^ 2 / (U : ℝ)) =
        8 * kernelMax bk t * (1 / (U : ℝ)) := by ring
    rw [hrew]
    calc 8 * kernelMax bk t * (1 / (U : ℝ))
        ≤ 8 * kernelMax bk t * (1 / (θ₀ * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (8 * kernelMax bk t / θ₀) * (1 / (n : ℝ)) := by field_simp [hθ₀.ne', hn_pos.ne']
  have htri := abs_sub_le
    ((#(unmatchedTuples g 2) : ℝ)⁻¹ *
      ∑ e ∈ unmatchedTuples g 2, (bk.M (t : ℂ) (σ (e 0).1) (σ (e 1).1)).re)
    (((U : ℝ) ^ 2)⁻¹ * ∑ e ∈ All, (bk.M (t : ℂ) (σ (e 0).1) (σ (e 1).1)).re) 1
  dsimp only [All] at hiid_eq htri
  dsimp only at hwo
  rw [hiid_eq] at htri hwo
  have hpoly_rew : kernelMax bk t * (D / θ₀) ^ 2 = (kernelMax bk t / θ₀ ^ 2) * D ^ 2 := by ring
  have h1 : 0 ≤ kernelMax bk t / θ₀ ^ 2 := by positivity
  have h2 : 0 ≤ 8 * kernelMax bk t / θ₀ := by positivity
  have h3 : 0 ≤ D ^ 2 := sq_nonneg D
  have h4 : 0 ≤ 1 / (n : ℝ) := by positivity
  dsimp only [unmatchedTuples] at htri ⊢
  nlinarith

/-- Loop-free vertex reweighting profile bound (`k = 0`, `l ≤ d`):
`|(#Inj)⁻¹ ∑_{e ∈ Inj} ∑_a π_a ∏_i M(a, σ (e i).1) - 1| ≤ C_v * (D² + 1 / n)`. -/
theorem vertex_reweight_profile_bound {d n j l : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hl : l ≤ d)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {bk : BetheKernel Ω} {t θ₀ : ℝ}
    (hk : SafeBetheKernel bk t) (hθ₀ : 0 < θ₀)
    (h2j_le : (2 * (j : ℝ)) / ((d * n : ℕ) : ℝ) ≤ 1 - θ₀) (hUl : l ≤ d * n - 2 * j)
    (hU1 : 1 ≤ d * n - 2 * j)
    {g : RegPairing d n} (hg : IsPartialPairingJ g j) (σ : Fin n → Ω) :
    let D := profileL1Dist (profileOf g σ) (profileCenter d n j bk t)
    let Mmax := kernelMax bk t
    let Cv : ℝ := (d : ℝ) ^ 2 * (1 + 2 * Mmax) ^ d * Mmax ^ 2 / θ₀ ^ 2 +
      2 * Mmax ^ d * (d : ℝ) ^ 2 / θ₀
    |(#(unmatchedTuples g l) : ℝ)⁻¹ *
        ∑ e ∈ unmatchedTuples g l, ∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t 0 l σ e a -
      1| ≤ Cv * (D ^ 2 + 1 / (n : ℝ)) := by
  intro D Mmax Cv
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hMmax1 : 1 ≤ Mmax := one_le_kernelMax hk
  have hMmax_nn : 0 ≤ Mmax := zero_le_one.trans hMmax1
  have hj2 : 2 * j < d * n := by omega
  set U : ℕ := d * n - 2 * j
  have hU_card : #(unmatchedHalfEdges g) = U := card_unmatchedHalfEdges hg
  have hU_ge : θ₀ * (n : ℝ) ≤ (U : ℝ) := unmatched_count_ge hd hn hθ₀ h2j_le hj2.le
  have hU_pos : (0 : ℝ) < (U : ℝ) := lt_of_lt_of_le (mul_pos hθ₀ hn_pos) hU_ge
  let All := Finset.univ.filter fun e : Fin l → RegHalfEdge d n => ∀ i, e i ∈ unmatchedHalfEdges g
  have hF_bd : ∀ e : Fin l → RegHalfEdge d n, (∀ i, e i ∈ unmatchedHalfEdges g) →
      |∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t 0 l σ e a| ≤ Mmax ^ d := fun e _ => by
    have hnn : 0 ≤ ∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t 0 l σ e a :=
      Finset.sum_nonneg fun a _ => mul_nonneg (hk.π_nonneg a) (by
        simp only [vertexWeight, pow_zero, one_mul]
        exact Finset.prod_nonneg fun i _ => hk.M_nonneg a _)
    rw [abs_of_nonneg hnn]
    calc ∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t 0 l σ e a
        ≤ ∑ a : Ω, (bk.π (t : ℂ) a).re * Mmax ^ d :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (by
            simp only [vertexWeight, pow_zero, one_mul]
            exact (Finset.prod_le_prod₀ (fun i _ => hk.M_nonneg a _)
              (fun i _ => M_re_le_kernelMax hk a _)).trans_eq (by simp [Mmax]) |>.trans
                (pow_le_pow_right₀ hMmax1 hl)) (hk.π_nonneg a)
      _ = Mmax ^ d := by rw [← Finset.sum_mul, hk.π_sum, one_mul]
  have hwo := abs_inj_tuples_avg_sub_iid_le (unmatchedHalfEdges g) l
    (by rw [hU_card]; omega) (by rw [hU_card]; omega)
    (F := fun e => ∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t 0 l σ e a)
    (B := Mmax ^ d) (pow_nonneg hMmax_nn d) hF_bd
  rw [hU_card] at hwo
  let χ : Ω → ℝ := fun a => ((intProfileOf g σ).uCount a : ℝ) / (U : ℝ)
  have ⟨hχ_nn, hχ_sum, hχ_l1⟩ := unmatched_spin_marginal_l1_le (bk := bk) (t := t) hn hj2 hg σ
  have hΔ_le : ∑ a : Ω, |χ a - (bk.π (t : ℂ) a).re| ≤ D / θ₀ := by
    have hUn : θ₀ ≤ (U : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hU_ge
    have hΔ_nn : 0 ≤ ∑ a : Ω, |χ a - (bk.π (t : ℂ) a).re| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [le_div_iff₀ hθ₀, mul_comm]
    exact (mul_le_mul_of_nonneg_right hUn hΔ_nn).trans hχ_l1
  have hΔ_le2 : ∑ a : Ω, |χ a - (bk.π (t : ℂ) a).re| ≤ 2 :=
    (Finset.sum_le_sum fun a _ => (abs_sub _ _).trans_eq
      (by rw [abs_of_nonneg (hχ_nn a), abs_of_nonneg (hk.π_nonneg a)])).trans_eq (by
        rw [Finset.sum_add_distrib, hχ_sum, hk.π_sum]; norm_num)
  have hiid_eq : ((U : ℝ) ^ l)⁻¹ *
      ∑ e ∈ All, ∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t 0 l σ e a =
      ∑ a : Ω, (bk.π (t : ℂ) a).re * (∑ b : Ω, (bk.M (t : ℂ) a b).re * χ b) ^ l := by
    have h := vertexWeight_iid_avg_eq (k := 0) (l := l) (bk := bk) (t := t) hg hU_pos σ
    simpa only [pow_zero, mul_one] using h
  have hpoly : |∑ a : Ω, (bk.π (t : ℂ) a).re * (∑ b : Ω, (bk.M (t : ℂ) a b).re * χ b) ^ l - 1| ≤
      (d : ℝ) ^ 2 * (1 + 2 * Mmax) ^ d * Mmax ^ 2 / θ₀ ^ 2 * D ^ 2 := by
    let u : Ω → ℝ := fun a => (∑ b : Ω, (bk.M (t : ℂ) a b).re * χ b) - 1
    have hu_eq : ∀ a, u a = ∑ b : Ω, (bk.M (t : ℂ) a b).re * (χ b - (bk.π (t : ℂ) b).re) := by
      intro a; dsimp only [u]; simp_rw [mul_sub, Finset.sum_sub_distrib, hk.M_row_sum a]
    have hu_bd : ∀ a, |u a| ≤ Mmax * ∑ b : Ω, |χ b - (bk.π (t : ℂ) b).re| := fun a => by
      rw [hu_eq a]
      calc |∑ b : Ω, (bk.M (t : ℂ) a b).re * (χ b - (bk.π (t : ℂ) b).re)|
          ≤ ∑ b : Ω, Mmax * |χ b - (bk.π (t : ℂ) b).re| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => by
              rw [abs_mul, abs_of_nonneg (hk.M_nonneg a b)]
              exact mul_le_mul_of_nonneg_right (M_re_le_kernelMax hk a b) (abs_nonneg _))
        _ = Mmax * ∑ b : Ω, |χ b - (bk.π (t : ℂ) b).re| := by rw [← Finset.mul_sum]
    have hu_le_2M : ∀ a, |u a| ≤ 2 * Mmax := fun a =>
      (hu_bd a).trans (by nlinarith)
    have hlin_zero : ∑ a : Ω, (bk.π (t : ℂ) a).re * u a = 0 := by
      simp_rw [hu_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ b : Ω, ∑ a : Ω, (bk.π (t : ℂ) a).re *
              ((bk.M (t : ℂ) a b).re * (χ b - (bk.π (t : ℂ) b).re))
          = ∑ b : Ω, (χ b - (bk.π (t : ℂ) b).re) *
              ∑ a : Ω, (bk.M (t : ℂ) b a).re * (bk.π (t : ℂ) a).re :=
            Finset.sum_congr rfl fun b _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by
                rw [hk.M_symm b a]; ring
        _ = ∑ b : Ω, (χ b - (bk.π (t : ℂ) b).re) :=
            Finset.sum_congr rfl fun b _ => by rw [hk.M_row_sum b, mul_one]
        _ = 0 := by rw [Finset.sum_sub_distrib, hχ_sum, hk.π_sum, sub_self]
    have hrew : ∑ a : Ω, (bk.π (t : ℂ) a).re * (∑ b : Ω, (bk.M (t : ℂ) a b).re * χ b) ^ l - 1 =
        ∑ a : Ω, (bk.π (t : ℂ) a).re * ((1 + u a) ^ l - 1 - (l : ℝ) * u a) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one, hk.π_sum, ← mul_left_comm (l : ℝ),
        ← Finset.mul_sum, hlin_zero, mul_zero, sub_zero]
      congr 1; exact Finset.sum_congr rfl fun a _ => by dsimp only [u]; ring
    rw [hrew]
    calc |∑ a : Ω, (bk.π (t : ℂ) a).re * ((1 + u a) ^ l - 1 - (l : ℝ) * u a)|
        ≤ ∑ a : Ω, (bk.π (t : ℂ) a).re *
            ((l : ℝ) ^ 2 * (1 + 2 * Mmax) ^ l * (Mmax * (D / θ₀)) ^ 2) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by
            rw [abs_mul, abs_of_nonneg (hk.π_nonneg a)]
            refine mul_le_mul_of_nonneg_left ?_ (hk.π_nonneg a)
            refine (abs_one_add_pow_sub_one_sub_mul_le l (by positivity) (hu_le_2M a)).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have huD : |u a| ≤ Mmax * (D / θ₀) :=
              (hu_bd a).trans (mul_le_mul_of_nonneg_left hΔ_le hMmax_nn)
            rw [← sq_abs (u a)]
            exact pow_le_pow_left₀ (abs_nonneg _) huD 2)
      _ = (l : ℝ) ^ 2 * (1 + 2 * Mmax) ^ l * (Mmax * (D / θ₀)) ^ 2 := by
          rw [← Finset.sum_mul, hk.π_sum, one_mul]
      _ ≤ (d : ℝ) ^ 2 * (1 + 2 * Mmax) ^ d * (Mmax * (D / θ₀)) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hlR : (l : ℝ) ≤ (d : ℝ) := by exact_mod_cast hl
          exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg l) hlR 2)
            (pow_le_pow_right₀ (by linarith) hl) (by positivity) (by positivity)
      _ = (d : ℝ) ^ 2 * (1 + 2 * Mmax) ^ d * Mmax ^ 2 / θ₀ ^ 2 * D ^ 2 := by ring
  have hwo_le : 2 * Mmax ^ d * ((l : ℝ) ^ 2 / (U : ℝ)) ≤
      (2 * Mmax ^ d * (d : ℝ) ^ 2 / θ₀) * (1 / (n : ℝ)) := by
    have hlR : (l : ℝ) ≤ (d : ℝ) := by exact_mod_cast hl
    have h1 : (l : ℝ) ^ 2 / (U : ℝ) ≤ (d : ℝ) ^ 2 / (θ₀ * (n : ℝ)) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg l) hlR 2)
        (mul_pos hθ₀ hn_pos) hU_ge
    calc 2 * Mmax ^ d * ((l : ℝ) ^ 2 / (U : ℝ))
        ≤ 2 * Mmax ^ d * ((d : ℝ) ^ 2 / (θ₀ * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 * Mmax ^ d * (d : ℝ) ^ 2 / θ₀) * (1 / (n : ℝ)) := by
          field_simp [hθ₀.ne', hn_pos.ne']
  have htri := abs_sub_le
    ((#(unmatchedTuples g l) : ℝ)⁻¹ *
      ∑ e ∈ unmatchedTuples g l, ∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t 0 l σ e a)
    (((U : ℝ) ^ l)⁻¹ *
      ∑ e ∈ All, ∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t 0 l σ e a) 1
  dsimp only [All] at hiid_eq htri
  dsimp only at hwo
  rw [hiid_eq] at htri hwo
  dsimp only [unmatchedTuples] at htri
  have h1 : 0 ≤ (d : ℝ) ^ 2 * (1 + 2 * Mmax) ^ d * Mmax ^ 2 / θ₀ ^ 2 := by positivity
  have h2 : 0 ≤ 2 * Mmax ^ d * (d : ℝ) ^ 2 / θ₀ := by positivity
  have h3 : 0 ≤ D ^ 2 := sq_nonneg D
  have h4 : 0 ≤ 1 / (n : ℝ) := by positivity
  dsimp only [Cv, unmatchedTuples]; nlinarith

/-- Self-loop vertex reweighting profile bound (`2 * k + l ≤ d`):
`|(#Inj)⁻¹ ∑_{e ∈ Inj} ∑_a π_a Ψ_{(k,l)}(σ, e, a) - ∑_a π_a M_{aa}^k| ≤ C_b * (D + 1 / n)`. -/
theorem loop_reweight_profile_bound {d n j k l : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hkl : 2 * k + l ≤ d) {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {bk : BetheKernel Ω}
    {t θ₀ : ℝ} (hk : SafeBetheKernel bk t) (hθ₀ : 0 < θ₀)
    (h2j_le : (2 * (j : ℝ)) / ((d * n : ℕ) : ℝ) ≤ 1 - θ₀) (hUl : l ≤ d * n - 2 * j)
    (hU1 : 1 ≤ d * n - 2 * j)
    {g : RegPairing d n} (hg : IsPartialPairingJ g j) (σ : Fin n → Ω) :
    let D := profileL1Dist (profileOf g σ) (profileCenter d n j bk t)
    let Mmax := kernelMax bk t
    let Cb : ℝ := (d : ℝ) * (1 + 2 * Mmax) ^ d * Mmax ^ (d + 1) / θ₀ +
      2 * Mmax ^ d * (d : ℝ) ^ 2 / θ₀
    |(#(unmatchedTuples g l) : ℝ)⁻¹ *
        ∑ e ∈ unmatchedTuples g l, ∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t k l σ e a -
      ∑ a : Ω, (bk.π (t : ℂ) a).re * ((bk.M (t : ℂ) a a).re) ^ k| ≤
      Cb * (D + 1 / (n : ℝ)) := by
  intro D Mmax Cb
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hMmax1 : 1 ≤ Mmax := one_le_kernelMax hk
  have hMmax_nn : 0 ≤ Mmax := zero_le_one.trans hMmax1
  have hkd : k ≤ d := by omega
  have hld : l ≤ d := by omega
  have hkld : k + l ≤ d := by omega
  have hj2 : 2 * j < d * n := by omega
  set U : ℕ := d * n - 2 * j
  have hU_card : #(unmatchedHalfEdges g) = U := card_unmatchedHalfEdges hg
  have hU_ge : θ₀ * (n : ℝ) ≤ (U : ℝ) := unmatched_count_ge hd hn hθ₀ h2j_le hj2.le
  have hU_pos : (0 : ℝ) < (U : ℝ) := lt_of_lt_of_le (mul_pos hθ₀ hn_pos) hU_ge
  let All := Finset.univ.filter fun e : Fin l → RegHalfEdge d n => ∀ i, e i ∈ unmatchedHalfEdges g
  have hF_bd : ∀ e : Fin l → RegHalfEdge d n, (∀ i, e i ∈ unmatchedHalfEdges g) →
      |∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t k l σ e a| ≤ Mmax ^ d := fun e _ => by
    have hnn : 0 ≤ ∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t k l σ e a :=
      Finset.sum_nonneg fun a _ => mul_nonneg (hk.π_nonneg a) (mul_nonneg
        (pow_nonneg (hk.M_nonneg a a) k) (Finset.prod_nonneg fun _ _ => hk.M_nonneg a _))
    rw [abs_of_nonneg hnn]
    calc ∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t k l σ e a
        ≤ ∑ a : Ω, (bk.π (t : ℂ) a).re * Mmax ^ d :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (by
            unfold vertexWeight
            have h1 := pow_le_pow_left₀ (hk.M_nonneg a a) (M_re_le_kernelMax hk a a) k
            have h2 : ∏ i : Fin l, (bk.M (t : ℂ) a (σ (e i).1)).re ≤ Mmax ^ l :=
              (Finset.prod_le_prod₀ (fun i _ => hk.M_nonneg a _)
                (fun i _ => M_re_le_kernelMax hk a _)).trans_eq (by simp [Mmax])
            exact (mul_le_mul h1 h2 (Finset.prod_nonneg fun i _ => hk.M_nonneg a _)
              (pow_nonneg hMmax_nn k)).trans_eq (pow_add Mmax k l).symm |>.trans
                (pow_le_pow_right₀ hMmax1 hkld)) (hk.π_nonneg a)
      _ = Mmax ^ d := by rw [← Finset.sum_mul, hk.π_sum, one_mul]
  have hwo := abs_inj_tuples_avg_sub_iid_le (unmatchedHalfEdges g) l
    (by rw [hU_card]; omega) (by rw [hU_card]; omega)
    (F := fun e => ∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t k l σ e a)
    (B := Mmax ^ d) (pow_nonneg hMmax_nn d) hF_bd
  rw [hU_card] at hwo
  let χ : Ω → ℝ := fun a => ((intProfileOf g σ).uCount a : ℝ) / (U : ℝ)
  have ⟨hχ_nn, hχ_sum, hχ_l1⟩ := unmatched_spin_marginal_l1_le (bk := bk) (t := t) hn hj2 hg σ
  have hΔ_le : ∑ a : Ω, |χ a - (bk.π (t : ℂ) a).re| ≤ D / θ₀ := by
    have hUn : θ₀ ≤ (U : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hU_ge
    have hΔ_nn : 0 ≤ ∑ a : Ω, |χ a - (bk.π (t : ℂ) a).re| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [le_div_iff₀ hθ₀, mul_comm]
    exact (mul_le_mul_of_nonneg_right hUn hΔ_nn).trans hχ_l1
  have hΔ_le2 : ∑ a : Ω, |χ a - (bk.π (t : ℂ) a).re| ≤ 2 :=
    (Finset.sum_le_sum fun a _ => (abs_sub _ _).trans_eq
      (by rw [abs_of_nonneg (hχ_nn a), abs_of_nonneg (hk.π_nonneg a)])).trans_eq (by
        rw [Finset.sum_add_distrib, hχ_sum, hk.π_sum]; norm_num)
  have hiid_eq : ((U : ℝ) ^ l)⁻¹ *
      ∑ e ∈ All, ∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t k l σ e a =
      ∑ a : Ω, (bk.π (t : ℂ) a).re * ((bk.M (t : ℂ) a a).re) ^ k *
        (∑ b : Ω, (bk.M (t : ℂ) a b).re * χ b) ^ l :=
    vertexWeight_iid_avg_eq (k := k) (l := l) (bk := bk) (t := t) hg hU_pos σ
  have hpoly : |∑ a : Ω, (bk.π (t : ℂ) a).re * ((bk.M (t : ℂ) a a).re) ^ k *
        (∑ b : Ω, (bk.M (t : ℂ) a b).re * χ b) ^ l -
      ∑ a : Ω, (bk.π (t : ℂ) a).re * ((bk.M (t : ℂ) a a).re) ^ k| ≤
      ((d : ℝ) * (1 + 2 * Mmax) ^ d * Mmax ^ (d + 1) / θ₀) * D := by
    let u : Ω → ℝ := fun a => (∑ b : Ω, (bk.M (t : ℂ) a b).re * χ b) - 1
    have hu_eq : ∀ a, u a = ∑ b : Ω, (bk.M (t : ℂ) a b).re * (χ b - (bk.π (t : ℂ) b).re) := by
      intro a; dsimp only [u]; simp_rw [mul_sub, Finset.sum_sub_distrib, hk.M_row_sum a]
    have hu_bd : ∀ a, |u a| ≤ Mmax * ∑ b : Ω, |χ b - (bk.π (t : ℂ) b).re| := fun a => by
      rw [hu_eq a]
      calc |∑ b : Ω, (bk.M (t : ℂ) a b).re * (χ b - (bk.π (t : ℂ) b).re)|
          ≤ ∑ b : Ω, Mmax * |χ b - (bk.π (t : ℂ) b).re| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => by
              rw [abs_mul, abs_of_nonneg (hk.M_nonneg a b)]
              exact mul_le_mul_of_nonneg_right (M_re_le_kernelMax hk a b) (abs_nonneg _))
        _ = Mmax * ∑ b : Ω, |χ b - (bk.π (t : ℂ) b).re| := by rw [← Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    calc |∑ a : Ω, ((bk.π (t : ℂ) a).re * ((bk.M (t : ℂ) a a).re) ^ k *
            (∑ b : Ω, (bk.M (t : ℂ) a b).re * χ b) ^ l -
          (bk.π (t : ℂ) a).re * ((bk.M (t : ℂ) a a).re) ^ k)|
        ≤ ∑ a : Ω, (bk.π (t : ℂ) a).re *
            (Mmax ^ d * ((d : ℝ) * (1 + 2 * Mmax) ^ d * (Mmax * (D / θ₀)))) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by
            have hrew : (bk.π (t : ℂ) a).re * ((bk.M (t : ℂ) a a).re) ^ k *
                (∑ b : Ω, (bk.M (t : ℂ) a b).re * χ b) ^ l -
              (bk.π (t : ℂ) a).re * ((bk.M (t : ℂ) a a).re) ^ k =
              (bk.π (t : ℂ) a).re * (((bk.M (t : ℂ) a a).re) ^ k * ((1 + u a) ^ l - 1)) := by
              dsimp only [u]; ring
            rw [hrew, abs_mul, abs_of_nonneg (hk.π_nonneg a), abs_mul,
              abs_of_nonneg (pow_nonneg (hk.M_nonneg a a) k)]
            have hu2M : |u a| ≤ 2 * Mmax := (hu_bd a).trans (by nlinarith)
            refine mul_le_mul_of_nonneg_left (mul_le_mul
              ((pow_le_pow_left₀ (hk.M_nonneg a a) (M_re_le_kernelMax hk a a) k).trans
                (pow_le_pow_right₀ hMmax1 hkd))
              ((abs_one_add_pow_sub_one_le l (by positivity) hu2M).trans
                (mul_le_mul (mul_le_mul (by exact_mod_cast hld)
                  (pow_le_pow_right₀ (by linarith) hld) (by positivity) (by positivity))
                  ((hu_bd a).trans (mul_le_mul_of_nonneg_left hΔ_le hMmax_nn))
                  (abs_nonneg _) (by positivity)))
              (abs_nonneg _) (pow_nonneg hMmax_nn d)) (hk.π_nonneg a))
      _ = Mmax ^ d * ((d : ℝ) * (1 + 2 * Mmax) ^ d * (Mmax * (D / θ₀))) := by
          rw [← Finset.sum_mul, hk.π_sum, one_mul]
      _ = ((d : ℝ) * (1 + 2 * Mmax) ^ d * Mmax ^ (d + 1) / θ₀) * D := by rw [pow_succ]; ring
  have hwo_le : 2 * Mmax ^ d * ((l : ℝ) ^ 2 / (U : ℝ)) ≤
      (2 * Mmax ^ d * (d : ℝ) ^ 2 / θ₀) * (1 / (n : ℝ)) := by
    have hlR : (l : ℝ) ≤ (d : ℝ) := by exact_mod_cast hld
    have h1 : (l : ℝ) ^ 2 / (U : ℝ) ≤ (d : ℝ) ^ 2 / (θ₀ * (n : ℝ)) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg l) hlR 2)
        (mul_pos hθ₀ hn_pos) hU_ge
    calc 2 * Mmax ^ d * ((l : ℝ) ^ 2 / (U : ℝ))
        ≤ 2 * Mmax ^ d * ((d : ℝ) ^ 2 / (θ₀ * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 * Mmax ^ d * (d : ℝ) ^ 2 / θ₀) * (1 / (n : ℝ)) := by
          field_simp [hθ₀.ne', hn_pos.ne']
  have htri := abs_sub_le
    ((#(unmatchedTuples g l) : ℝ)⁻¹ *
      ∑ e ∈ unmatchedTuples g l, ∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t k l σ e a)
    (((U : ℝ) ^ l)⁻¹ *
      ∑ e ∈ All, ∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t k l σ e a)
    (∑ a : Ω, (bk.π (t : ℂ) a).re * ((bk.M (t : ℂ) a a).re) ^ k)
  dsimp only [All] at hiid_eq htri
  dsimp only at hwo
  rw [hiid_eq] at htri hwo
  dsimp only [unmatchedTuples] at htri
  have h1 : 0 ≤ (d : ℝ) * (1 + 2 * Mmax) ^ d * Mmax ^ (d + 1) / θ₀ := by positivity
  have h2 : 0 ≤ 2 * Mmax ^ d * (d : ℝ) ^ 2 / θ₀ := by positivity
  have h3 : 0 ≤ D := profileL1Dist_nonneg _ _
  have h4 : 0 ≤ 1 / (n : ℝ) := by positivity
  dsimp only [Cb, unmatchedTuples]; nlinarith

/-- Exact size-biased identity for inserting one uniform unmatched edge
(Appendix E.3, Step 2(a)). -/
private lemma edge_sizebiased_identity {d n j : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {bk : BetheKernel Ω} {t s : ℝ}
    (hk : SafeBetheKernel bk t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hj2 : 2 * (j + 1) ≤ d * n)
    (ha_j : 0 < partialFirstMoment d n j bk t)
    (ha_j1 : 0 < partialFirstMoment d n (j + 1) bk t) :
    let H : RegPairing d n × (Fin n → Ω) → ℝ := fun y =>
      (#(unmatchedTuples y.1 2) : ℝ)⁻¹ *
        ∑ e ∈ unmatchedTuples y.1 2, (bk.M (t : ℂ) (y.2 (e 0).1) (y.2 (e 1).1)).re
    (partialFirstMoment d n (j + 1) bk t / partialFirstMoment d n j bk t) *
        (gFreeEnergy d n (j + 1) bk t s - gFreeEnergy d n j bk t s) =
      (∫ x, H x.1 * (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) - gFreeEnergy d n j bk t s)
        ∂((plantedPartialMeasure d n j bk t).prod (revealMeasure n s))) +
      edgeIncTerm d n j bk t s := by
  intro H
  have hprob_q : IsProbabilityMeasure (plantedPartialMeasure d n j bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha_j
  have hprob_q1 : IsProbabilityMeasure (plantedPartialMeasure d n (j + 1) bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha_j1
  have hprob_b : IsProbabilityMeasure (bernoulliBoolMeasure s) :=
    isProbabilityMeasure_bernoulliBoolMeasure hs0 hs1
  have hprob_r : IsProbabilityMeasure (revealMeasure n s) :=
    isProbabilityMeasure_revealMeasure n hs0 hs1
  let G (g : RegPairing d n) : ℝ := ∑ σ : Fin n → Ω, ∑ ξ : Fin n → Bool,
    partialConfigWeight bk g t σ * (∏ v : Fin n, (bernoulliBoolMeasure s).real {ξ v}) *
      (pinnedFreeEnergy bk t (g, σ, ξ) - gFreeEnergy d n j bk t s)
  have hLHS_G : (partialFirstMoment d n (j + 1) bk t / partialFirstMoment d n j bk t) *
      (gFreeEnergy d n (j + 1) bk t s - gFreeEnergy d n j bk t s) =
      (partialFirstMoment d n j bk t)⁻¹ * ∫ g', G g' ∂cmPartialMeasure d n (j + 1) := by
    have h1 : gFreeEnergy d n (j + 1) bk t s - gFreeEnergy d n j bk t s =
        ∫ x, (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) - gFreeEnergy d n j bk t s)
          ∂((plantedPartialMeasure d n (j + 1) bk t).prod (revealMeasure n s)) := by
      rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
        one_smul]; rfl
    rw [h1, revealMeasure, integral_prod_pi_eq_sum (plantedPartialMeasure d n (j + 1) bk t)
      (fun _ : Fin n => bernoulliBoolMeasure s)
      (fun x => pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) - gFreeEnergy d n j bk t s),
      Fintype.sum_prod_type, integral_fintype Integrable.of_finite, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g' _ => ?_
    simp only [smul_eq_mul, G, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ξ _ => ?_
    rw [plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha_j1]
    field_simp [ha_j.ne', ha_j1.ne']
  rw [hLHS_G, cmPartialMeasure_succ_avg hj2 G, integral_fintype Integrable.of_finite]
  have hRHS_sum : (∫ x, H x.1 * (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) -
        gFreeEnergy d n j bk t s)
        ∂((plantedPartialMeasure d n j bk t).prod (revealMeasure n s))) +
      edgeIncTerm d n j bk t s =
      (partialFirstMoment d n j bk t)⁻¹ * ∑ g : RegPairing d n,
        (cmPartialMeasure d n j).real {g} *
          ((#(unmatchedTuples g 2) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g 2,
            ∑ ξ : Fin n → Bool, (∏ v : Fin n, (bernoulliBoolMeasure s).real {ξ v}) *
              ∑ σ : Fin n → Ω, partialConfigWeight bk g t σ *
                ((bk.M (t : ℂ) (σ (e 0).1) (σ (e 1).1)).re *
                    (pinnedFreeEnergy bk t (g, σ, ξ) - gFreeEnergy d n j bk t s) +
                  edgeCondMean bk g t σ ξ e * Real.log (edgeCondMean bk g t σ ξ e))) := by
    rw [edgeIncTerm, ← integral_add Integrable.of_finite Integrable.of_finite, revealMeasure,
      integral_prod_pi_eq_sum (plantedPartialMeasure d n j bk t)
        (fun _ : Fin n => bernoulliBoolMeasure s)
        (fun x => H x.1 * (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) -
          gFreeEnergy d n j bk t s) +
          (#(unmatchedTuples x.1.1 2) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples x.1.1 2,
            edgeCondMean bk x.1.1 t x.1.2 x.2 e *
              Real.log (edgeCondMean bk x.1.1 t x.1.2 x.2 e)),
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    let term (σ : Fin n → Ω) (ξ : Fin n → Bool) (e : Fin 2 → RegHalfEdge d n) : ℝ :=
      (partialFirstMoment d n j bk t)⁻¹ * (cmPartialMeasure d n j).real {g} *
        (#(unmatchedTuples g 2) : ℝ)⁻¹ *
        (∏ v : Fin n, (bernoulliBoolMeasure s).real {ξ v}) *
        partialConfigWeight bk g t σ *
        ((bk.M (t : ℂ) (σ (e 0).1) (σ (e 1).1)).re *
            (pinnedFreeEnergy bk t (g, σ, ξ) - gFreeEnergy d n j bk t s) +
          edgeCondMean bk g t σ ξ e * Real.log (edgeCondMean bk g t σ ξ e))
    have hL : ∑ σ : Fin n → Ω, (plantedPartialMeasure d n j bk t).real {(g, σ)} *
        ∑ ξ : Fin n → Bool, (∏ v : Fin n, (bernoulliBoolMeasure s).real {ξ v}) *
          (H (g, σ) * (pinnedFreeEnergy bk t (g, σ, ξ) - gFreeEnergy d n j bk t s) +
            (#(unmatchedTuples g 2) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g 2,
              edgeCondMean bk g t σ ξ e * Real.log (edgeCondMean bk g t σ ξ e)) =
        ∑ σ : Fin n → Ω, ∑ ξ : Fin n → Bool, ∑ e ∈ unmatchedTuples g 2, term σ ξ e := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      have hcomb : H (g, σ) * (pinnedFreeEnergy bk t (g, σ, ξ) - gFreeEnergy d n j bk t s) +
          (#(unmatchedTuples g 2) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g 2,
            edgeCondMean bk g t σ ξ e * Real.log (edgeCondMean bk g t σ ξ e) =
          (#(unmatchedTuples g 2) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g 2,
            ((bk.M (t : ℂ) (σ (e 0).1) (σ (e 1).1)).re *
                (pinnedFreeEnergy bk t (g, σ, ξ) - gFreeEnergy d n j bk t s) +
              edgeCondMean bk g t σ ξ e * Real.log (edgeCondMean bk g t σ ξ e)) := by
        dsimp only [H]
        rw [mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
      rw [hcomb, ← mul_assoc, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha_j]
      dsimp only [term]; field_simp [ha_j.ne']
    have hR : (partialFirstMoment d n j bk t)⁻¹ * ((cmPartialMeasure d n j).real {g} *
          ((#(unmatchedTuples g 2) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g 2,
            ∑ ξ : Fin n → Bool, (∏ v : Fin n, (bernoulliBoolMeasure s).real {ξ v}) *
              ∑ σ : Fin n → Ω, partialConfigWeight bk g t σ *
                ((bk.M (t : ℂ) (σ (e 0).1) (σ (e 1).1)).re *
                    (pinnedFreeEnergy bk t (g, σ, ξ) - gFreeEnergy d n j bk t s) +
                  edgeCondMean bk g t σ ξ e * Real.log (edgeCondMean bk g t σ ξ e)))) =
        ∑ e ∈ unmatchedTuples g 2, ∑ ξ : Fin n → Bool, ∑ σ : Fin n → Ω, term σ ξ e := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun ξ _ =>
        Finset.sum_congr rfl fun σ _ => by dsimp only [term]; ring
    rw [hL, hR]
    calc ∑ σ : Fin n → Ω, ∑ ξ : Fin n → Bool, ∑ e ∈ unmatchedTuples g 2, term σ ξ e
        = ∑ σ : Fin n → Ω, ∑ e ∈ unmatchedTuples g 2, ∑ ξ : Fin n → Bool, term σ ξ e :=
          Finset.sum_congr rfl fun σ _ => Finset.sum_comm
      _ = ∑ e ∈ unmatchedTuples g 2, ∑ σ : Fin n → Ω, ∑ ξ : Fin n → Bool, term σ ξ e :=
          Finset.sum_comm
      _ = ∑ e ∈ unmatchedTuples g 2, ∑ ξ : Fin n → Bool, ∑ σ : Fin n → Ω, term σ ξ e :=
          Finset.sum_congr rfl fun e _ => Finset.sum_comm
  rw [hRHS_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [smul_eq_mul]
  by_cases hgJ : IsPartialPairingJ g j
  · congr 2
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    congr 1
    rcases mem_unmatchedTuples.mp he with ⟨hfix, hinj⟩
    have hxy : e 0 ≠ e 1 := hinj.ne (by decide)
    dsimp only [G]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have hlog_id := edge_mask_fiber_log_eq hk g ξ e
    have hadd_id : ∑ σ : Fin n → Ω, partialConfigWeight bk (insertEdge g (e 0) (e 1)) t σ *
        (pinnedFreeEnergy bk t (insertEdge g (e 0) (e 1), σ, ξ) - gFreeEnergy d n j bk t s) =
        (∑ σ : Fin n → Ω, partialConfigWeight bk g t σ *
          (bk.M (t : ℂ) (σ (e 0).1) (σ (e 1).1)).re *
          (pinnedFreeEnergy bk t (g, σ, ξ) - gFreeEnergy d n j bk t s)) +
        ∑ σ : Fin n → Ω, partialConfigWeight bk g t σ *
          (bk.M (t : ℂ) (σ (e 0).1) (σ (e 1).1)).re *
          Real.log (edgeCondMean bk g t σ ξ e) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [partialConfigWeight_insertEdge bk hgJ.1 t σ (hfix 0) (hfix 1) hxy]
      by_cases hcw0 : partialConfigWeight bk g t σ = 0
      · simp [hcw0]
      · have hcw_pos : 0 < partialConfigWeight bk g t σ :=
          lt_of_le_of_ne (hk.partialConfigWeight_nonneg g σ) (Ne.symm hcw0)
        have hpin_pos : 0 < pinnedPartitionFn bk g t σ ξ :=
          pinnedPartitionFn_pos_of_pos hk hcw_pos ξ
        have hpin_ins : pinnedPartitionFn bk (insertEdge g (e 0) (e 1)) t σ ξ =
            pinnedPartitionFn bk g t σ ξ * edgeCondMean bk g t σ ξ e := by
          calc pinnedPartitionFn bk (insertEdge g (e 0) (e 1)) t σ ξ
              = ∑ ς ∈ Finset.univ.filter (fun ς : Fin n → Ω => ∀ v, ξ v = true → ς v = σ v),
                  partialConfigWeight bk g t ς * (bk.M (t : ℂ) (ς (e 0).1) (ς (e 1).1)).re := by
                unfold pinnedPartitionFn
                exact Finset.sum_congr rfl fun ς _ =>
                  partialConfigWeight_insertEdge bk hgJ.1 t ς (hfix 0) (hfix 1) hxy
            _ = pinnedPartitionFn bk g t σ ξ * edgeCondMean bk g t σ ξ e := by
                unfold edgeCondMean pinnedGibbsProb
                simp only [hpin_pos.ne', ↓reduceIte, ite_mul, zero_mul, ← Finset.sum_filter,
                  div_mul_eq_mul_div, ← Finset.sum_div]
                rw [mul_div_cancel₀ _ hpin_pos.ne']
        by_cases hM0 : (bk.M (t : ℂ) (σ (e 0).1) (σ (e 1).1)).re = 0
        · simp [hM0]
        · have hM_pos : 0 < (bk.M (t : ℂ) (σ (e 0).1) (σ (e 1).1)).re :=
            lt_of_le_of_ne (hk.M_nonneg _ _) (Ne.symm hM0)
          have hx_pos : 0 < edgeCondMean bk g t σ ξ e := by
            have hterm : pinnedGibbsProb bk g t σ ξ σ *
                (bk.M (t : ℂ) (σ (e 0).1) (σ (e 1).1)).re ≤ edgeCondMean bk g t σ ξ e := by
              unfold edgeCondMean
              exact Finset.single_le_sum
                (f := fun ς => pinnedGibbsProb bk g t σ ξ ς *
                  (bk.M (t : ℂ) (ς (e 0).1) (ς (e 1).1)).re)
                (fun ς _ => mul_nonneg (pinnedGibbsProb_nonneg hk g σ ξ ς)
                  (hk.M_nonneg _ _)) (Finset.mem_univ σ)
            have hg_self : 0 < pinnedGibbsProb bk g t σ ξ σ := by
              unfold pinnedGibbsProb
              simp only [hpin_pos.ne', ↓reduceIte, implies_true]
              exact div_pos hcw_pos hpin_pos
            exact lt_of_lt_of_le (mul_pos hg_self hM_pos) hterm
          have hF_eq : pinnedFreeEnergy bk t (insertEdge g (e 0) (e 1), σ, ξ) =
              pinnedFreeEnergy bk t (g, σ, ξ) + Real.log (edgeCondMean bk g t σ ξ e) := by
            unfold pinnedFreeEnergy
            rw [hpin_ins, Real.log_mul hpin_pos.ne' hx_pos.ne']; ring
          rw [hF_eq]; ring
    rw [show (∑ σ : Fin n → Ω, partialConfigWeight bk (insertEdge g (e 0) (e 1)) t σ *
          (∏ v : Fin n, (bernoulliBoolMeasure s).real {ξ v}) *
          (pinnedFreeEnergy bk t (insertEdge g (e 0) (e 1), σ, ξ) - gFreeEnergy d n j bk t s)) =
        (∏ v : Fin n, (bernoulliBoolMeasure s).real {ξ v}) *
          ∑ σ : Fin n → Ω, partialConfigWeight bk (insertEdge g (e 0) (e 1)) t σ *
            (pinnedFreeEnergy bk t (insertEdge g (e 0) (e 1), σ, ξ) - gFreeEnergy d n j bk t s) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => by ring,
      hadd_id, hlog_id, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun σ _ => by ring
  · have hcm0 : (cmPartialMeasure d n j).real {g} = 0 := by
      rw [cmPartialMeasure, Measure.real, Finset.uniformOn_coe_finset_apply_singleton]
      simp [hgJ]
    simp [hcm0]

/-- **Step 2(a) — Edge-insertion first-moment ratio and free-energy increment**:
uniformly over `s ∈ [0, 1]`, `n ≥ n₀`, and `j` with `θ₀ ≤ 2 j / (d n) ≤ 1 - θ₀` and
`2 (j + 1) ≤ d n`:
1. `a_{n,j} > 0` and `a_{n,j+1} > 0`,
2. `|a_{n,j+1} / a_{n,j} - 1| ≤ C_r * log(n + 1) / n`,
3. `|g_{n,j+1} - g_{n,j} - A_e(n, j)| ≤ C_g * log(n + 1)² / √n`. -/
theorem edge_insertion_ratio_and_increment {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t θ₀ : ℝ} (hk : SafeBetheKernel bk t)
    (hθ₀ : 0 < θ₀) :
    ∃ C_r C_g : ℝ, 0 < C_r ∧ 0 < C_g ∧ ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ (n j : ℕ), n₀ ≤ n → 2 * (j + 1) ≤ d * n →
        θ₀ ≤ (2 * (j : ℝ)) / ((d * n : ℕ) : ℝ) →
        (2 * (j : ℝ)) / ((d * n : ℕ) : ℝ) ≤ 1 - θ₀ →
        0 < partialFirstMoment d n j bk t ∧
          0 < partialFirstMoment d n (j + 1) bk t ∧
          |partialFirstMoment d n (j + 1) bk t / partialFirstMoment d n j bk t - 1| ≤
            C_r * (Real.log ((n : ℝ) + 1) / (n : ℝ)) ∧
          |gFreeEnergy d n (j + 1) bk t s - gFreeEnergy d n j bk t s -
              edgeIncTerm d n j bk t s| ≤
            C_g * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := by
  have : Nonempty Ω := hk.nonempty
  obtain ⟨_, _, _, _, _, _, n₁, hn₁, hE3⟩ := lemma_E3_planted_partial_profiles hd bk t hθ₀
    hk.π_pos hk.π_sum hk.M_nonneg hk.P_eq hk.M_row_sum hk.quad_le_one hk.exists_switch
  obtain ⟨C2, hC2, n₂, hn₂, hmom2⟩ := plantedPartial_profile_moment_le hd hk hθ₀ (m := 2) (by omega)
  obtain ⟨C4, hC4, n₃, hn₃, hmom4⟩ := plantedPartial_profile_moment_le hd hk hθ₀ (m := 4) (by omega)
  obtain ⟨V, hV, n₄, hn₄, hvar⟩ := variance_pinnedFreeEnergy_le hd hk hθ₀
  let Ce : ℝ := kernelMax bk t / θ₀ ^ 2 + 8 * kernelMax bk t / θ₀
  have hCe_pos : 0 < Ce := by have := one_le_kernelMax hk; dsimp only [Ce]; positivity
  let Cr : ℝ := Ce * (C2 + 1)
  have hCr_pos : 0 < Cr := by positivity
  let n₆ : ℕ := Nat.ceil ((8 * Cr) ^ 2) + 3
  let N₀ : ℕ := max n₁ (max n₂ (max n₃ (max n₄ n₆)))
  have hN₀3 : 3 ≤ N₀ := le_trans (by omega : 3 ≤ n₆)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_max_right _ _))))
  let Be : ℝ := 1 + (kernelMax bk t) ^ 2
  let Ccov : ℝ := Real.sqrt (2 * Ce ^ 2 * (C4 + 1) * V)
  let Cg : ℝ := 2 * (Ccov + Cr * Be) + 1
  refine ⟨Cr, Cg, hCr_pos, by positivity, N₀, hN₀3, fun s hs0 hs1 n j hn hj2 hθ_lo hθ_hi => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : n₂ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn3 : n₃ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) hn))
  have hn4 : n₄ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
  have hn6 : n₆ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
  have hn3' : 3 ≤ n := le_trans hN₀3 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdn_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd (by omega))
  have hlog_ge1 : (1 : ℝ) ≤ Real.log ((n : ℝ) + 1) := by
    have hexp1 : Real.exp 1 ≤ 4 := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
        linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have hhalf_pos : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hhalf
        rw [← Real.exp_neg, neg_div, neg_neg] at hinv; norm_num at hinv; exact hinv
      have hsq : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
      rw [hsq]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h4 : Real.exp 1 ≤ (n : ℝ) + 1 := hexp1.trans (by exact_mod_cast (by omega : 4 ≤ n + 1))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h4
  have hj0 : 2 * j ≤ d * n := by omega
  have hθ_lo_succ : θ₀ ≤ (2 * ((j + 1 : ℕ) : ℝ)) / ((d * n : ℕ) : ℝ) :=
    hθ_lo.trans (div_le_div_of_nonneg_right (by push_cast; linarith) hdn_pos.le)
  have ha_j : 0 < partialFirstMoment d n j bk t := (hE3 n j hn1 hj0 hθ_lo).1
  have ha_j1 : 0 < partialFirstMoment d n (j + 1) bk t := (hE3 n (j + 1) hn1 hj2 hθ_lo_succ).1
  have hprob_q : IsProbabilityMeasure (plantedPartialMeasure d n j bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha_j
  have hU2 : 2 ≤ d * n - 2 * j := by omega
  let H : RegPairing d n × (Fin n → Ω) → ℝ := fun y =>
    (#(unmatchedTuples y.1 2) : ℝ)⁻¹ *
      ∑ e ∈ unmatchedTuples y.1 2, (bk.M (t : ℂ) (y.2 (e 0).1) (y.2 (e 1).1)).re
  have hratio_eq : partialFirstMoment d n (j + 1) bk t / partialFirstMoment d n j bk t =
      ∫ y, H y ∂plantedPartialMeasure d n j bk t := by
    rw [partialFirstMoment, cmPartialMeasure_succ_avg hj2 (fun g' => partialPartitionFn bk g' t),
      integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite, Finset.sum_div]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hgJ : IsPartialPairingJ g j
    · rw [smul_eq_mul, div_eq_mul_inv, mul_assoc, mul_comm _ (partialFirstMoment d n j bk t)⁻¹,
        ← mul_assoc]
      have hpart : (#(unmatchedTuples g 2) : ℝ)⁻¹ *
          ∑ e ∈ unmatchedTuples g 2, partialPartitionFn bk (insertEdge g (e 0) (e 1)) t =
          ∑ σ : Fin n → Ω, partialConfigWeight bk g t σ * H (g, σ) := by
        simp only [partialPartitionFn, H]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        rcases mem_unmatchedTuples.mp he with ⟨hfix, hinj⟩
        rw [partialConfigWeight_insertEdge bk hgJ.1 t σ (hfix 0) (hfix 1) (hinj.ne (by decide))]
        ring
      rw [hpart, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [smul_eq_mul, plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha_j]; ring
    · have hcm0 : (cmPartialMeasure d n j).real {g} = 0 := by
        rw [cmPartialMeasure, Measure.real, Finset.uniformOn_coe_finset_apply_singleton]
        simp [hgJ]
      simp only [smul_eq_mul, hcm0, zero_mul, zero_div]
      symm; refine Finset.sum_eq_zero fun σ _ => ?_
      rw [plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha_j, hcm0]; simp
  have hH_bd : ∀ y : RegPairing d n × (Fin n → Ω),
      0 < (plantedPartialMeasure d n j bk t).real {y} →
      |H y - 1| ≤ Ce * (profileL1Dist (profileOf y.1 y.2) (profileCenter d n j bk t) ^ 2 +
        1 / (n : ℝ)) := fun y hy => by
    have hgJ := plantedPartialMeasure_supp_isPartialPairingJ hk.π_nonneg hk.M_nonneg ha_j hy
    exact edge_reweight_profile_bound hd (by omega) hk hθ₀ hθ_hi hU2 hgJ y.2
  have hratio_err : |partialFirstMoment d n (j + 1) bk t / partialFirstMoment d n j bk t - 1| ≤
      Cr * (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by
    rw [hratio_eq]
    have h1 : ∫ y, H y ∂plantedPartialMeasure d n j bk t - 1 =
        ∫ y, (H y - 1) ∂plantedPartialMeasure d n j bk t := by
      rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
        one_smul]
    rw [h1]
    have habs_le : |∫ y, (H y - 1) ∂plantedPartialMeasure d n j bk t| ≤
        ∫ y, Ce * (profileL1Dist (profileOf y.1 y.2) (profileCenter d n j bk t) ^ 2 +
          1 / (n : ℝ)) ∂plantedPartialMeasure d n j bk t := by
      refine abs_integral_le_integral_abs.trans ?_
      rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
      refine Finset.sum_le_sum fun y _ => ?_
      simp only [smul_eq_mul]
      by_cases hy0 : (plantedPartialMeasure d n j bk t).real {y} = 0
      · simp [hy0]
      · exact mul_le_mul_of_nonneg_left
          (hH_bd y (lt_of_le_of_ne measureReal_nonneg (Ne.symm hy0))) measureReal_nonneg
    refine habs_le.trans ?_
    rw [integral_const_mul, integral_add Integrable.of_finite (integrable_const _),
      integral_const, probReal_univ, one_smul]
    have hm2 := hmom2 n j hn2 hj0 hθ_lo
    rw [Real.sq_sqrt (by positivity)] at hm2
    have h1n_le : 1 / (n : ℝ) ≤ Real.log ((n : ℝ) + 1) / (n : ℝ) :=
      div_le_div_of_nonneg_right hlog_ge1 hn_pos.le
    have hadd := add_le_add hm2 h1n_le
    calc Ce * ((∫ y, profileL1Dist (profileOf y.1 y.2) (profileCenter d n j bk t) ^ 2
            ∂plantedPartialMeasure d n j bk t) + 1 / (n : ℝ))
        ≤ Ce * (C2 * (Real.log ((n : ℝ) + 1) / (n : ℝ)) + Real.log ((n : ℝ) + 1) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hadd hCe_pos.le
      _ = Cr * (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by dsimp only [Cr]; ring
  let P := (plantedPartialMeasure d n j bk t).prod (revealMeasure n s)
  have hsb := edge_sizebiased_identity hk hs0 hs1 hj2 ha_j ha_j1
  have hcov_bd : |∫ x, H x.1 * (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) -
      gFreeEnergy d n j bk t s) ∂P| ≤ Ccov * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := by
    have hcs := plantedPartial_cov_le_of_sq_bound hk hs0 hs1 ha_j H 1
    have hH2 : ∫ y, (H y - 1) ^ 2 ∂plantedPartialMeasure d n j bk t ≤
        2 * Ce ^ 2 * (C4 + 1) * (Real.log ((n : ℝ) + 1) / (n : ℝ)) ^ 2 := by
      have hpt2 : ∫ y, (H y - 1) ^ 2 ∂plantedPartialMeasure d n j bk t ≤
          ∫ y, 2 * Ce ^ 2 * (profileL1Dist (profileOf y.1 y.2) (profileCenter d n j bk t) ^ 4 +
            (1 / (n : ℝ)) ^ 2) ∂plantedPartialMeasure d n j bk t := by
        rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
        refine Finset.sum_le_sum fun y _ => ?_
        simp only [smul_eq_mul]
        by_cases hy0 : (plantedPartialMeasure d n j bk t).real {y} = 0
        · simp [hy0]
        · refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
          have h1 := hH_bd y (lt_of_le_of_ne measureReal_nonneg (Ne.symm hy0))
          have h2 : (H y - 1) ^ 2 ≤ (Ce * (profileL1Dist (profileOf y.1 y.2)
              (profileCenter d n j bk t) ^ 2 + 1 / (n : ℝ))) ^ 2 := by
            rw [← sq_abs (H y - 1)]
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          have h3 : (profileL1Dist (profileOf y.1 y.2) (profileCenter d n j bk t) ^ 2 +
              1 / (n : ℝ)) ^ 2 ≤ 2 * (profileL1Dist (profileOf y.1 y.2)
              (profileCenter d n j bk t) ^ 4 + (1 / (n : ℝ)) ^ 2) := by
            have := sq_nonneg (profileL1Dist (profileOf y.1 y.2)
              (profileCenter d n j bk t) ^ 2 - 1 / (n : ℝ))
            linarith
          calc (H y - 1) ^ 2 ≤ Ce ^ 2 * (profileL1Dist (profileOf y.1 y.2)
                  (profileCenter d n j bk t) ^ 2 + 1 / (n : ℝ)) ^ 2 := by
                rwa [mul_pow] at h2
            _ ≤ Ce ^ 2 * (2 * (profileL1Dist (profileOf y.1 y.2)
                  (profileCenter d n j bk t) ^ 4 + (1 / (n : ℝ)) ^ 2)) :=
                mul_le_mul_of_nonneg_left h3 (sq_nonneg Ce)
            _ = _ := by ring
      refine hpt2.trans ?_
      rw [integral_const_mul, integral_add Integrable.of_finite (integrable_const _),
        integral_const, probReal_univ, one_smul]
      have hm4 := hmom4 n j hn3 hj0 hθ_lo
      have hsq4 : (Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ))) ^ 4 =
          (Real.log ((n : ℝ) + 1) / (n : ℝ)) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
      rw [hsq4] at hm4
      have h1n2 : (1 / (n : ℝ)) ^ 2 ≤ (Real.log ((n : ℝ) + 1) / (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hlog_ge1 hn_pos.le) 2
      have hadd := add_le_add hm4 h1n2
      calc 2 * Ce ^ 2 * ((∫ y, profileL1Dist (profileOf y.1 y.2) (profileCenter d n j bk t) ^ 4
              ∂plantedPartialMeasure d n j bk t) + (1 / (n : ℝ)) ^ 2)
          ≤ 2 * Ce ^ 2 * (C4 * (Real.log ((n : ℝ) + 1) / (n : ℝ)) ^ 2 +
              (Real.log ((n : ℝ) + 1) / (n : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hadd (by positivity)
        _ = 2 * Ce ^ 2 * (C4 + 1) * (Real.log ((n : ℝ) + 1) / (n : ℝ)) ^ 2 := by ring
    have hV_bd : ∫ x, (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) - gFreeEnergy d n j bk t s) ^ 2
        ∂P ≤ V * (n : ℝ) * Real.log ((n : ℝ) + 1) := hvar s hs0 hs1 n j hn4 hj0 hθ_lo
    have hprod_le : Real.sqrt (∫ y, (H y - 1) ^ 2 ∂plantedPartialMeasure d n j bk t) *
        Real.sqrt (∫ x, (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) -
          gFreeEnergy d n j bk t s) ^ 2 ∂P) ≤
        Ccov * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := by
      refine (mul_le_mul (Real.sqrt_le_sqrt hH2) (Real.sqrt_le_sqrt hV_bd)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_
      rw [← Real.sqrt_mul (by positivity)]
      have hrew : 2 * Ce ^ 2 * (C4 + 1) * (Real.log ((n : ℝ) + 1) / (n : ℝ)) ^ 2 *
          (V * (n : ℝ) * Real.log ((n : ℝ) + 1)) =
          (2 * Ce ^ 2 * (C4 + 1) * V) * (Real.log ((n : ℝ) + 1) ^ 3 / (n : ℝ)) := by
        field_simp [hn_pos.ne']
      rw [hrew, Real.sqrt_mul (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have h34 : Real.log ((n : ℝ) + 1) ^ 3 / (n : ℝ) ≤
          (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hn_pos.le, ← pow_mul]
        exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hlog_ge1 (by omega)) hn_pos.le
      exact (Real.sqrt_le_sqrt h34).trans_eq (Real.sqrt_sq (by positivity))
    exact hcs.trans hprod_le
  have hr_ge_half : (1 / 2 : ℝ) ≤ partialFirstMoment d n (j + 1) bk t /
      partialFirstMoment d n j bk t := by
    have hlog_le : Real.log ((n : ℝ) + 1) ≤ 4 * Real.sqrt (n : ℝ) := by
      have h1 : Real.log (Real.sqrt ((n : ℝ) + 1)) ≤ Real.sqrt ((n : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
      rw [Real.log_sqrt (by linarith)] at h1
      have h2 : Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
        have h4n : (n : ℝ) + 1 ≤ 4 * (n : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 4 * n)
        calc Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (4 * (n : ℝ)) := Real.sqrt_le_sqrt h4n
          _ = Real.sqrt 4 * Real.sqrt (n : ℝ) := Real.sqrt_mul (by norm_num) _
          _ = 2 * Real.sqrt (n : ℝ) := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      linarith
    have hsq_ge : 8 * Cr ≤ Real.sqrt (n : ℝ) := by
      have hceil : (8 * Cr) ^ 2 ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((8 * Cr) ^ 2) ≤ n))
      calc 8 * Cr = Real.sqrt ((8 * Cr) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hceil
    have hlog_div : Real.log ((n : ℝ) + 1) / (n : ℝ) ≤ 1 / (2 * Cr) := by
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      calc Real.log ((n : ℝ) + 1) / (n : ℝ)
          ≤ 4 * Real.sqrt (n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hlog_le hn_pos.le
        _ = 4 * Real.sqrt (n : ℝ) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
            rw [Real.mul_self_sqrt hn_pos.le]
        _ = 4 / Real.sqrt (n : ℝ) := by field_simp [hsq_pos.ne']
        _ ≤ 4 / (8 * Cr) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq_ge
        _ = 1 / (2 * Cr) := by field_simp [hCr_pos.ne']; ring
    have herr_half : |partialFirstMoment d n (j + 1) bk t /
        partialFirstMoment d n j bk t - 1| ≤ 1 / 2 :=
      hratio_err.trans ((mul_le_mul_of_nonneg_left hlog_div hCr_pos.le).trans_eq
        (by field_simp [hCr_pos.ne']))
    linarith [(abs_le.mp herr_half).1]
  refine ⟨ha_j, ha_j1, hratio_err, ?_⟩
  set r : ℝ := partialFirstMoment d n (j + 1) bk t / partialFirstMoment d n j bk t
  set Δg : ℝ := gFreeEnergy d n (j + 1) bk t s - gFreeEnergy d n j bk t s
  set Ae : ℝ := edgeIncTerm d n j bk t s
  set Ecov : ℝ := ∫ x, H x.1 * (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) -
    gFreeEnergy d n j bk t s) ∂P
  have hr_id : r * (Δg - Ae) = Ecov - (r - 1) * Ae := by linarith
  have hAe_bd : |Ae| ≤ Be := abs_edgeIncTerm_le hk hs0 hs1 ha_j
  have hratio_sq : Real.log ((n : ℝ) + 1) / (n : ℝ) ≤
      Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ) := by
    have hsq_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (n : ℝ) := Real.sqrt_sq hn_pos.le
    calc Real.log ((n : ℝ) + 1) / (n : ℝ)
        ≤ Real.log ((n : ℝ) + 1) ^ 2 / (n : ℝ) :=
          div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
      _ ≤ Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.mpr hn_pos) hsq_le_n
  have h1 : |Δg - Ae| ≤ 2 * |r * (Δg - Ae)| := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < r)]
    have := mul_le_mul_of_nonneg_right hr_ge_half (abs_nonneg (Δg - Ae))
    linarith
  have h2 : |r * (Δg - Ae)| ≤ |Ecov| + |r - 1| * |Ae| := by
    rw [hr_id]; exact (abs_sub _ _).trans_eq (by rw [abs_mul])
  have h3 : |r - 1| * |Ae| ≤ Cr * Be * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := by
    calc |r - 1| * |Ae| ≤ (Cr * (Real.log ((n : ℝ) + 1) / (n : ℝ))) * Be :=
          mul_le_mul hratio_err hAe_bd (abs_nonneg _) (by positivity)
      _ = Cr * Be * (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by ring
      _ ≤ Cr * Be * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio_sq (by positivity)
  have hpos_rate : 0 ≤ Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ) := by positivity
  have hsum : 2 * (|Ecov| + |r - 1| * |Ae|) ≤
      2 * (Ccov + Cr * Be) * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := by
    have h4 : |Ecov| + |r - 1| * |Ae| ≤
        (Ccov + Cr * Be) * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := by
      have := add_le_add hcov_bd h3; linarith
    linarith
  have hfinal : 2 * (Ccov + Cr * Be) * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) ≤
      Cg * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := by
    dsimp only [Cg]; linarith
  linarith

end EdgeReweightingAndIncrement

/-! ### 3. Binomial Central Window and Reindexing Shifts (Eq. `eq:rsb-binomial-reindex`) -/

section BinomialWindowAndReindex

/-- Central binomial window `ℳ_m = {j ∈ {0, …, m} | |j - θ m / 2| ≤ √n log n}`
(Appendix E.3, Step 2). -/
@[expose] noncomputable def binomWindow (n m : ℕ) (θ : ℝ) : Finset ℕ :=
  (Finset.range (m + 1)).filter fun j =>
    |(j : ℝ) - θ * (m : ℝ) / 2| ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ)

/-- Binomially smoothed free energy `f_n = ∑_{j ∈ ℳ_{dn}} b_{dn}(j) g_{n,j}`
(Appendix E.3, Step 2). -/
@[expose] noncomputable def smoothedFreeEnergy (d n : ℕ) {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] (bk : BetheKernel Ω) (t s θ : ℝ) : ℝ :=
  ∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j * gFreeEnergy d n j bk t s

/-- Two-sided Hoeffding tail for `Bin(m, p)`:
`Pr[|Bin(m, p) - m p| ≥ r] ≤ 2 exp(-2 r² / m)`. -/
theorem binom_abs_sub_tail_le {m : ℕ} (hm : 0 < m) {p r : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr : 0 ≤ r) :
    ∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ => r ≤ |(j : ℝ) - (m : ℝ) * p|),
      binomPMF m p j ≤ 2 * Real.exp (-2 * r ^ 2 / (m : ℝ)) := by
  let q : Bool → ℝ := fun b => if b = true then p else 1 - p
  let f : Bool → ℝ := fun b => if b = true then 1 else 0
  have hhoef := hoeffding_iid_sum (m := m) (β := Bool) (p := q)
    (fun b => by cases b <;> simp [q] <;> linarith) (by simp [q]) (f := f) zero_lt_one
    (fun x y _ _ => by cases x <;> cases y <;> simp [f]) hm hr
  rw [show (∑ b : Bool, q b * f b) = p by simp [q, f], one_pow, mul_one] at hhoef
  refine le_trans ?_ hhoef
  let wt : (Fin m → Bool) → ℕ := fun x => #(Finset.univ.filter fun i : Fin m => x i = true)
  have hsum_f : ∀ x : Fin m → Bool, (∑ i : Fin m, f (x i)) = (wt x : ℝ) := fun x => by
    simp [f, wt, Finset.sum_boole]
  have hprod_q : ∀ x : Fin m → Bool,
      ∏ i : Fin m, q (x i) = p ^ wt x * (1 - p) ^ (m - wt x) := fun x => by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => x i = true)]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin m => x i = true), q (x i) = p ^ wt x := by
      calc _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin m => x i = true), p :=
              Finset.prod_congr rfl fun i hi => by simp [q, (Finset.mem_filter.mp hi).2]
        _ = p ^ wt x := by rw [Finset.prod_const]
    have hcard_not : #(Finset.univ.filter (fun i : Fin m => ¬ x i = true)) = m - wt x := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun i => x i = true)
      rw [Finset.card_univ, Fintype.card_fin] at htot; dsimp only [wt]; omega
    have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ x i = true), q (x i) =
        (1 - p) ^ (m - wt x) := by
      calc _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin m => ¬ x i = true), (1 - p) :=
              Finset.prod_congr rfl fun i hi => by
                have hne : x i ≠ true := (Finset.mem_filter.mp hi).2; simp [q, hne]
        _ = (1 - p) ^ (m - wt x) := by rw [Finset.prod_const, hcard_not]
    rw [h1, h2]
  let Sx := Finset.univ.filter fun x : Fin m → Bool =>
    r ≤ |(∑ i : Fin m, f (x i)) - (m : ℝ) * p|
  let Sj := (Finset.range (m + 1)).filter fun j : ℕ => r ≤ |(j : ℝ) - (m : ℝ) * p|
  have hmaps : ∀ x ∈ Sx, wt x ∈ Sj := fun x hx => by
    have hr' := (Finset.mem_filter.mp hx).2; rw [hsum_f x] at hr'
    have hle : wt x ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr'⟩
  have hfib_card : ∀ j ∈ Sj, #(Sx.filter fun x => wt x = j) = Nat.choose m j := fun j hj => by
    have hj_r : r ≤ |(j : ℝ) - (m : ℝ) * p| := (Finset.mem_filter.mp hj).2
    have hbij : #(Sx.filter fun x => wt x = j) =
        #((Finset.univ : Finset (Fin m)).powersetCard j) :=
      Finset.card_bij (fun x _ => Finset.univ.filter fun i : Fin m => x i = true)
        (fun x hx =>
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩)
        (fun x₁ _ x₂ _ h => funext fun i => by
          have hi := Finset.ext_iff.mp h i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all)
        (fun U hU => by
          let x : Fin m → Bool := fun i => decide (i ∈ U)
          have hfilt : Finset.univ.filter (fun i : Fin m => x i = true) = U := by
            ext i; simp [x]
          have hwt : wt x = j := by
            rw [show wt x = #U from congrArg Finset.card hfilt]
            exact (Finset.mem_powersetCard.mp hU).2
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by rw [hsum_f x, hwt]; exact hj_r⟩, hwt⟩, hfilt⟩)
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have heq : ∑ x ∈ Sx, ∏ i : Fin m, q (x i) = ∑ j ∈ Sj, binomPMF m p j := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_congr rfl fun x hx => by rw [hprod_q x, (Finset.mem_filter.mp hx).2],
      Finset.sum_const, nsmul_eq_mul, hfib_card j hj, binomPMF, mul_assoc]
  exact heq.symm.le

/-- Elementary growth bound: for any `ε > 0`, `√n log n ≤ ε n` for all sufficiently large `n`. -/
theorem exists_sqrt_mul_log_le_mul {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ ε * (n : ℝ) := by
  refine ⟨Nat.ceil ((4 / ε) ^ 4) + 3, by omega, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hceil : (4 / ε) ^ 4 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((4 / ε) ^ 4) ≤ n))
  have h1 : (4 / ε) ^ 2 ≤ Real.sqrt (n : ℝ) :=
    (Real.sqrt_sq (by positivity)).symm.trans_le
      ((Real.sqrt_le_sqrt (by rw [← pow_mul])).trans (Real.sqrt_le_sqrt hceil))
  have h2 : 4 / ε ≤ Real.sqrt (Real.sqrt (n : ℝ)) :=
    (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt h1)
  have h4 : Real.log (n : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (n : ℝ)) := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos))
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hn_pos.le] at h; linarith
  have hlog : Real.log (n : ℝ) ≤ ε * Real.sqrt (n : ℝ) := by
    have h3 : 4 ≤ ε * Real.sqrt (Real.sqrt (n : ℝ)) := (div_le_iff₀' hε).mp h2
    have h4' : 4 * Real.sqrt (Real.sqrt (n : ℝ)) ≤ ε * Real.sqrt (n : ℝ) :=
      (mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)).trans_eq
        (by rw [mul_assoc, Real.mul_self_sqrt (Real.sqrt_nonneg _)])
    linarith
  calc Real.sqrt (n : ℝ) * Real.log (n : ℝ)
      ≤ Real.sqrt (n : ℝ) * (ε * Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _)
    _ = ε * (n : ℝ) := by rw [mul_left_comm, Real.mul_self_sqrt hn_pos.le]

/-- **Central-window admissibility (Appendix E.3, Step 2)**: for `θ ∈ (0, 1)`,
`θ₀ = min θ (1 - θ) / 2`, and all sufficiently large `n`, every `m ∈ [d n, d n + d]`,
`j ∈ binomWindow n m θ`, and shift `k ≤ 2 d` satisfy `k ≤ j`, `2 (j + k) ≤ d n`,
`θ₀ ≤ 2 (j - k) / (d n)`, and `2 (j + k) / (d n) ≤ 1 - θ₀`. -/
theorem binom_window_admissible {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let θ₀ : ℝ := min θ (1 - θ) / 2
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n m j k : ℕ, n₀ ≤ n → d * n ≤ m → m ≤ d * n + d →
      j ∈ binomWindow n m θ → k ≤ 2 * d →
      k ≤ j ∧ 2 * (j + k) ≤ d * n ∧
        θ₀ ≤ (2 * ((j - k : ℕ) : ℝ)) / ((d * n : ℕ) : ℝ) ∧
        (2 * ((j + k : ℕ) : ℝ)) / ((d * n : ℕ) : ℝ) ≤ 1 - θ₀ := by
  intro θ₀
  have hθ₀_pos : 0 < θ₀ := by dsimp only [θ₀]; exact half_pos (lt_min hθ0 (sub_pos.mpr hθ1))
  obtain ⟨n₁, hn₁, hgrow⟩ := exists_sqrt_mul_log_le_mul (ε := θ₀ / 4) (by positivity)
  let n₂ : ℕ := Nat.ceil (16 * (d : ℝ) / θ₀) + 3
  refine ⟨max n₁ n₂, le_trans hn₁ (le_max_left _ _), fun n m j k hn hmlo hmhi hj hk => ?_⟩
  have hn_n1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn_n2 : n₂ ≤ n := le_trans (le_max_right _ _) hn
  have hn3 : 3 ≤ n := le_trans hn₁ hn_n1
  have hdn_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd (by omega))
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hwin : |(j : ℝ) - θ * (m : ℝ) / 2| ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ) :=
    (Finset.mem_filter.mp hj).2
  have hgr := hgrow n hn_n1
  have h16d : 16 * (d : ℝ) ≤ θ₀ * (n : ℝ) := (div_le_iff₀' hθ₀_pos).mp
    ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (16 * (d : ℝ) / θ₀) ≤ n)))
  have hθ_lo_2 : 2 * θ₀ ≤ θ := by
    have : θ₀ ≤ θ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two; linarith
  have hθ_hi_2 : θ ≤ 1 - 2 * θ₀ := by
    have : θ₀ ≤ (1 - θ) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two; linarith
  have hm_lo : (d : ℝ) * (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmlo
  have hm_hi : (m : ℝ) ≤ (d : ℝ) * (n : ℝ) + (d : ℝ) := by exact_mod_cast hmhi
  have hk_le : (k : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hk
  have hj_lo : θ₀ * ((d * n : ℕ) : ℝ) / 2 + (k : ℝ) ≤ (j : ℝ) := by
    have h1 := (abs_le.mp hwin).1
    have hθm : 2 * θ₀ * ((d : ℝ) * (n : ℝ)) / 2 ≤ θ * (m : ℝ) / 2 := by nlinarith
    rw [Nat.cast_mul]; nlinarith
  have hj_hi : (j : ℝ) + (k : ℝ) ≤ (1 - θ₀) * ((d * n : ℕ) : ℝ) / 2 := by
    have h1 := (abs_le.mp hwin).2
    have hθm : θ * (m : ℝ) / 2 ≤ (1 - 2 * θ₀) * ((d : ℝ) * (n : ℝ)) / 2 + (d : ℝ) / 2 := by
      nlinarith
    rw [Nat.cast_mul]; nlinarith
  have hkj : k ≤ j := by
    exact_mod_cast (show (k : ℝ) ≤ (j : ℝ) by nlinarith [mul_pos hθ₀_pos hdn_pos])
  have h2jk : 2 * (j + k) ≤ d * n := by
    have h : (2 * ((j + k : ℕ) : ℝ)) ≤ ((d * n : ℕ) : ℝ) := by
      rw [Nat.cast_add]; nlinarith [mul_pos hθ₀_pos hdn_pos]
    exact_mod_cast h
  refine ⟨hkj, h2jk, ?_, ?_⟩
  · rw [le_div_iff₀ hdn_pos, Nat.cast_sub hkj]; linarith
  · rw [div_le_iff₀ hdn_pos, Nat.cast_add]; linarith

private lemma binomPMF_succ_sub_abs_le {m j : ℕ} {p : ℝ} (hjm : j < m) (hp0 : 0 ≤ p)
    (hp1 : p < 1) :
    |binomPMF m p (j + 1) - binomPMF m p j| ≤
      ((|(j : ℝ) - (m : ℝ) * p| + 1) / (((j : ℝ) + 1) * (1 - p))) * binomPMF m p j := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hden : 0 < ((j : ℝ) + 1) * (1 - p) := by positivity
  have hstep : ((j : ℝ) + 1) * (1 - p) * binomPMF m p (j + 1) =
      ((m - j : ℕ) : ℝ) * p * binomPMF m p j := by
    have hchR : ((j : ℝ) + 1) * (Nat.choose m (j + 1) : ℝ) =
        ((m - j : ℕ) : ℝ) * (Nat.choose m j : ℝ) := by
      exact_mod_cast (by linarith [Nat.choose_succ_right_eq m j] :
        (j + 1) * Nat.choose m (j + 1) = (m - j) * Nat.choose m j)
    dsimp only [binomPMF]
    rw [pow_succ p j, show (1 - p) ^ (m - j) = (1 - p) ^ (m - (j + 1)) * (1 - p) by
      rw [← pow_succ, show m - (j + 1) + 1 = m - j by omega]]
    linear_combination (p ^ j * (1 - p) ^ (m - (j + 1)) * p * (1 - p)) * hchR
  have hdiff : ((j : ℝ) + 1) * (1 - p) * (binomPMF m p (j + 1) - binomPMF m p j) =
      ((m : ℝ) * p - (j : ℝ) - (1 - p)) * binomPMF m p j := by
    rw [mul_sub, hstep, Nat.cast_sub hjm.le]; ring
  have hpmf_nn : 0 ≤ binomPMF m p j := by dsimp only [binomPMF]; positivity
  have hnum : |(m : ℝ) * p - (j : ℝ) - (1 - p)| ≤ |(j : ℝ) - (m : ℝ) * p| + 1 := by
    have h1 := abs_sub ((m : ℝ) * p - (j : ℝ)) (1 - p)
    rw [abs_sub_comm ((m : ℝ) * p) (j : ℝ), abs_of_pos h1p] at h1; linarith
  have habs := congrArg abs hdiff
  rw [abs_mul, abs_of_pos hden, abs_mul, abs_of_nonneg hpmf_nn] at habs
  rw [div_mul_eq_mul_div, le_div_iff₀' hden, habs]
  exact mul_le_mul_of_nonneg_right hnum hpmf_nn

/-- Single-step forward binomial reindexing on `binomWindow n (d * n) θ` (`H (j + 1)` vs `H j`). -/
private lemma binom_reindex_step_add {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ (B : ℝ), 0 ≤ B → ∀ (H : ℕ → ℝ), (∀ j, |H j| ≤ B) →
        |∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j * H (j + 1) -
          ∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j * H j| ≤
          C * B * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
  let θ₀ : ℝ := min θ (1 - θ) / 2
  have hθ₀_pos : 0 < θ₀ := half_pos (lt_min hθ0 (sub_pos.mpr hθ1))
  obtain ⟨n₁, hn₁, hadm⟩ := binom_window_admissible hd hθ0 hθ1
  let p : ℝ := θ / 2
  have hp0 : 0 < p := half_pos hθ0
  have hp1 : p < 1 := by dsimp only [p]; linarith
  have h1p : (1 / 2 : ℝ) ≤ 1 - p := by dsimp only [p]; linarith
  let C₁ : ℝ := 8 / θ₀ + 6 / Real.sqrt ((d : ℝ) * p * (1 - p))
  refine ⟨C₁, by positivity, max n₁ 4, by omega, fun n hn B hB H hH => ?_⟩
  have hn_n1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hneg1 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
        linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      rw [show Real.exp (-1) = Real.exp (-1 / 2) * Real.exp (-1 / 2) by
        rw [← Real.exp_add]; norm_num]
      nlinarith
    have hexp1 : Real.exp 1 ≤ (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hneg1 (Real.exp_pos 1).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      exact (by linarith : Real.exp 1 ≤ 4).trans (by exact_mod_cast hn4)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
  let S : ℕ := d * n
  let W : Finset ℕ := binomWindow n S θ
  let W_in : Finset ℕ := W.filter fun j => j + 1 ∈ W
  let W_hi : Finset ℕ := W.filter fun j => j + 1 ∉ W
  let W_img : Finset ℕ := W_in.image (· + 1)
  have hW_img_sub : W_img ⊆ W := fun j' hj' => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'; exact (Finset.mem_filter.mp hj).2
  have hdecomp :
      ∑ j ∈ W, binomPMF S p j * H (j + 1) - ∑ j ∈ W, binomPMF S p j * H j =
        ∑ j ∈ W_in, (binomPMF S p j - binomPMF S p (j + 1)) * H (j + 1) +
        ∑ j ∈ W_hi, binomPMF S p j * H (j + 1) -
        ∑ j ∈ W \ W_img, binomPMF S p j * H j := by
    have hsum1 := (Finset.sum_filter_add_sum_filter_not W (fun j => j + 1 ∈ W)
      (fun j => binomPMF S p j * H (j + 1))).symm
    have hsum2 : ∑ j ∈ W, binomPMF S p j * H j =
        ∑ j ∈ W_in, binomPMF S p (j + 1) * H (j + 1) +
          ∑ j ∈ W \ W_img, binomPMF S p j * H j := by
      rw [← Finset.sum_sdiff hW_img_sub (f := fun j => binomPMF S p j * H j), add_comm]
      congr 1; exact Finset.sum_image (fun _ _ _ _ h => Nat.succ_injective h)
    have hsub : ∑ j ∈ W_in, binomPMF S p j * H (j + 1) -
        ∑ j ∈ W_in, binomPMF S p (j + 1) * H (j + 1) =
        ∑ j ∈ W_in, (binomPMF S p j - binomPMF S p (j + 1)) * H (j + 1) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => (sub_mul _ _ _).symm
    rw [hsum1, hsum2]; linarith
  have hW_between : ∀ {a b c : ℕ}, a ∈ W → c ∈ W → a ≤ b → b ≤ c → b ∈ W := by
    intro a b c ha hc hab hbc
    have ha' := Finset.mem_filter.mp ha; have hc' := Finset.mem_filter.mp hc
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hc'.1; omega), ?_⟩
    have haR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hcR : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast hbc
    rw [abs_le] at ha' hc' ⊢; constructor <;> linarith [ha'.2.1, hc'.2.2]
  have hcard_hi : #W_hi ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Finset.mem_filter.mp ha).2
        (hW_between (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 (Nat.le_succ a) hlt)
    · exact (Finset.mem_filter.mp hb).2
        (hW_between (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp ha).1 (Nat.le_succ b) hgt)
  have hcard_lo : #(W \ W_img) ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    by_contra hne
    have hmem_img : ∀ x y : ℕ, x ∈ W → y ∈ W → x < y → y ∈ W_img := fun x y hx hy hxy =>
      Finset.mem_image.mpr ⟨y - 1, Finset.mem_filter.mpr
        ⟨hW_between hx hy (by omega) (by omega), by rw [Nat.sub_add_cancel (by omega)]; exact hy⟩,
        Nat.sub_add_cancel (by omega)⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Finset.mem_sdiff.mp hb).2
        (hmem_img a b (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 hlt)
    · exact (Finset.mem_sdiff.mp ha).2
        (hmem_img b a (Finset.mem_sdiff.mp hb).1 (Finset.mem_sdiff.mp ha).1 hgt)
  have hbd_bdry : ∀ (T : Finset ℕ) (_ : T ⊆ W) (_ : #T ≤ 1) (F : ℕ → ℝ) (_ : ∀ j, |F j| ≤ B),
      |∑ j ∈ T, binomPMF S p j * F j| ≤
        (3 / Real.sqrt ((d : ℝ) * p * (1 - p))) * B * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
    intro T hTW hT1 F hF
    have hnn : 0 ≤ (3 / Real.sqrt ((d : ℝ) * p * (1 - p))) * B *
        (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by positivity
    calc |∑ j ∈ T, binomPMF S p j * F j|
        ≤ ∑ j ∈ T, |binomPMF S p j * F j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ T, (3 / Real.sqrt ((d : ℝ) * p * (1 - p))) * B *
            (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := Finset.sum_le_sum fun j hj => by
          have hjS : j ≤ S :=
            Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (hTW hj)).1)
          have hmax := binomial_max_pmf_le (Nat.mul_pos hd (by omega) : 1 ≤ S) hp0 hp1 hjS
          have hsqrt : Real.sqrt ((S : ℝ) * p * (1 - p)) =
              Real.sqrt ((d : ℝ) * p * (1 - p)) * Real.sqrt (n : ℝ) := by
            rw [show (S : ℝ) * p * (1 - p) = ((d : ℝ) * p * (1 - p)) * (n : ℝ) by
              dsimp only [S]; push_cast; ring, Real.sqrt_mul (by positivity)]
          rw [hsqrt, ← div_div, div_eq_mul_inv (3 / _)] at hmax
          have hinv : (Real.sqrt (n : ℝ))⁻¹ ≤ Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
            rw [div_eq_mul_inv]; exact le_mul_of_one_le_left (inv_nonneg.mpr hsq_pos.le) hlog_ge1
          have hpt := hmax.trans (mul_le_mul_of_nonneg_left hinv (by positivity))
          rw [abs_mul, abs_of_nonneg (by dsimp only [binomPMF]; positivity)]
          linarith [mul_le_mul hpt (hF j) (abs_nonneg _) (by positivity)]
      _ = (#T : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hT1) hnn
      _ = _ := one_mul _
  have hbd_hi :=
    hbd_bdry W_hi (Finset.filter_subset _ _) hcard_hi (fun j => H (j + 1)) (fun j => hH (j + 1))
  have hbd_lo := hbd_bdry (W \ W_img) Finset.sdiff_subset hcard_lo H hH
  have hbd_in : |∑ j ∈ W_in, (binomPMF S p j - binomPMF S p (j + 1)) * H (j + 1)| ≤
      (8 / θ₀) * B * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
    have hsum_le1 : ∑ j ∈ W_in, binomPMF S p j ≤ 1 := by
      have hsub : W_in ⊆ Finset.range (S + 1) := fun j hj =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
      have htot : ∑ j ∈ Finset.range (S + 1), binomPMF S p j = 1 := by
        have h := add_pow p (1 - p) S; rw [add_sub_cancel, one_pow] at h
        rw [h]; exact Finset.sum_congr rfl fun _ _ => by dsimp only [binomPMF]; ring
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
        dsimp only [binomPMF]; positivity).trans_eq htot
    have hterm : ∀ j ∈ W_in,
        |(binomPMF S p j - binomPMF S p (j + 1)) * H (j + 1)| ≤
          ((8 / θ₀) * B * (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) * binomPMF S p j := by
      intro j hj
      have hjW : j ∈ W := (Finset.mem_filter.mp hj).1
      have hA := hadm n S j 1 hn_n1 le_rfl (by omega) hjW (by omega)
      have hwin : |(j : ℝ) - (S : ℝ) * p| ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
        have hw := (Finset.mem_filter.mp hjW).2
        rwa [show θ * (S : ℝ) / 2 = (S : ℝ) * p by dsimp only [p]; ring] at hw
      have hstep := binomPMF_succ_sub_abs_le (by omega : j < S) hp0.le hp1
      rw [abs_sub_comm] at hstep
      have hnum : |(j : ℝ) - (S : ℝ) * p| + 1 ≤ 2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
        nlinarith
      have hj_lo : θ₀ * (n : ℝ) / 2 ≤ (j : ℝ) + 1 := by
        have hA0 := (hadm n S j 0 hn_n1 le_rfl (by omega) hjW (by omega)).2.2.1
        have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd (by omega))
        rw [Nat.sub_zero, le_div_iff₀ hSpos] at hA0
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hSn : (n : ℝ) ≤ (S : ℝ) := by dsimp only [S]; push_cast; nlinarith
        dsimp only [θ₀] at hθ₀_pos ⊢; nlinarith
      have hden_lo : θ₀ * (n : ℝ) / 4 ≤ ((j : ℝ) + 1) * (1 - p) := by nlinarith
      have hfrac : (|(j : ℝ) - (S : ℝ) * p| + 1) / (((j : ℝ) + 1) * (1 - p)) ≤
          (8 / θ₀) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
        calc (|(j : ℝ) - (S : ℝ) * p| + 1) / (((j : ℝ) + 1) * (1 - p))
            ≤ (2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ))) / (θ₀ * (n : ℝ) / 4) :=
              div_le_div₀ (by positivity) hnum (by positivity) hden_lo
          _ = (2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ))) /
                (θ₀ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / 4) := by
              rw [Real.mul_self_sqrt hn_pos.le]
          _ = (8 / θ₀) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
              field_simp [hθ₀_pos.ne', hsq_pos.ne']; ring
      rw [abs_mul]
      have hdiff_le : |binomPMF S p j - binomPMF S p (j + 1)| ≤
          (8 / θ₀) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) * binomPMF S p j :=
        hstep.trans (mul_le_mul_of_nonneg_right hfrac (by dsimp only [binomPMF]; positivity))
      linarith [mul_le_mul hdiff_le (hH (j + 1)) (abs_nonneg _)
        (by dsimp only [binomPMF]; positivity)]
    calc |∑ j ∈ W_in, (binomPMF S p j - binomPMF S p (j + 1)) * H (j + 1)|
        ≤ ∑ j ∈ W_in, |(binomPMF S p j - binomPMF S p (j + 1)) * H (j + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ W_in, ((8 / θ₀) * B * (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) *
            binomPMF S p j := Finset.sum_le_sum hterm
      _ = ((8 / θ₀) * B * (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) *
            ∑ j ∈ W_in, binomPMF S p j := (Finset.mul_sum _ _ _).symm
      _ ≤ _ * 1 := mul_le_mul_of_nonneg_left hsum_le1 (by positivity)
      _ = _ := mul_one _
  rw [hdecomp]
  set s1 := ∑ j ∈ W_in, (binomPMF S p j - binomPMF S p (j + 1)) * H (j + 1)
  set s2 := ∑ j ∈ W_hi, binomPMF S p j * H (j + 1)
  set s3 := ∑ j ∈ W \ W_img, binomPMF S p j * H j
  have htri : |s1 + s2 - s3| ≤ |s1| + |s2| + |s3| :=
    (abs_sub (s1 + s2) s3).trans (add_le_add (abs_add_le s1 s2) le_rfl)
  have htot : (8 / θ₀) * B * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) +
      (3 / Real.sqrt ((d : ℝ) * p * (1 - p))) * B * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) +
      (3 / Real.sqrt ((d : ℝ) * p * (1 - p))) * B * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) =
      C₁ * B * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by dsimp only [C₁]; ring
  linarith

/-- **Forward binomial reindexing (Appendix E.3, Step 2)**: shifting a uniformly bounded
observable `H` by any `k : ℕ` inside `binomWindow n (d * n) θ` changes its binomial expectation
by at most `k * C * B * (log n / √n)`. -/
theorem binom_reindex_shift_add {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ (n k : ℕ), n₀ ≤ n → ∀ (B : ℝ), 0 ≤ B → ∀ (H : ℕ → ℝ), (∀ j, |H j| ≤ B) →
        |∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j * H (j + k) -
          ∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j * H j| ≤
          (k : ℝ) * C * B * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
  obtain ⟨C, hC, n₀, hn₀, hstep⟩ := binom_reindex_step_add hd hθ0 hθ1
  refine ⟨C, hC, n₀, hn₀, fun n k hn B hB H hH => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := hstep n hn B hB (fun r => H (r + k)) (fun r => hH (r + k))
    have heq : ∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j * H (j + (k + 1)) =
        ∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j * H ((j + 1) + k) :=
      Finset.sum_congr rfl fun j _ => by congr 2; omega
    rw [heq]
    have htri := abs_sub_le
      (∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j * H ((j + 1) + k))
      (∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j * H (j + k))
      (∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j * H j)
    have hadd : ((k + 1 : ℕ) : ℝ) * C * B * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) =
        C * B * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) +
          (k : ℝ) * C * B * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by push_cast; ring
    linarith

/-- **Backward binomial reindexing (Appendix E.3, Step 2)**: shifting a uniformly bounded
observable `H` backward by any `k : ℕ` inside `binomWindow n (d * n) θ` changes its binomial
expectation by at most `k * C * B * (log n / √n)`. -/
theorem binom_reindex_shift_sub {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ (n k : ℕ), n₀ ≤ n → ∀ (B : ℝ), 0 ≤ B → ∀ (H : ℕ → ℝ), (∀ j, |H j| ≤ B) →
        |∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j * H (j - k) -
          ∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j * H j| ≤
          (k : ℝ) * C * B * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
  obtain ⟨C, hC, n₀, hn₀, hadd⟩ := binom_reindex_shift_add hd hθ0 hθ1
  refine ⟨C, hC, n₀, hn₀, fun n k hn B hB H hH => ?_⟩
  have h := hadd n k hn B hB (fun r => H (r - k)) (fun r => hH (r - k))
  have heq : ∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j * H (j + k - k) =
      ∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j * H j :=
    Finset.sum_congr rfl fun j _ => by rw [Nat.add_sub_cancel]
  rw [heq, abs_sub_comm] at h
  exact h

end BinomialWindowAndReindex

end Papers.arxiv_2610_40510

