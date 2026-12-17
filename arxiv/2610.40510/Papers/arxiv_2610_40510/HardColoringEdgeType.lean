module

/-
Formalization of:
  Zejia Chen, Chunyang Wang, Xinyuan Zhang,
  "Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold"
  (arXiv:2610.40510v2, 2026), https://arxiv.org/abs/2610.40510.
Source sections: Appendix B (`lem:hard-coloring-edge-type`, Step 2).
-/

public import Papers.arxiv_2610_40510.HardColoringSwitch

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact

/-!
# Hard-Coloring Edge-Type Concentration (Lemma B.2)

Unconditional edge-type concentration for Appendix B of
Chen–Wang–Zhang (arXiv:2610.40510v2):
1. Vertex color-count `L²` concentration (`vertexSpinCount_l2_le`,
   `vertexSpinCount_l2_tendsto_zero`) from geometric replica symmetry and color symmetry.
2. Edge-color potential `Ψ_δ` (`edgePotential`), exact single-switch increments, and vanishing of
   the determinantal residual `𝔼_{ℙ_col}[R(Q)] → 0` (`edgeDetResidual_tendsto_zero`).
3. Algebraic matrix rigidity (`edge_matrix_rigidity`) and compactness yielding **Lemma B.2**
   (`hard_coloring_edge_type`, `lem:hard-coloring-edge-type`, 100% unconditional).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset Nat ProbabilityTheory

/-! ### 1. Vertex Color-Count Concentration -/

section VertexConcentration

private lemma vertexSpinCount_l2_per_graph {d n q : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (a : Fin q)
    {m : RegPairing d n} (hm : m ∈ simpleColorablePairingsFinset d n q) :
    ∑ σ : Fin n → Fin q,
        (if IsProperPairingColoring m σ then 1 / (coloringCountPairing (q := q) m : ℝ) else 0) *
          ((vertexSpinCount σ a : ℝ) / (n : ℝ) - 1 / (q : ℝ)) ^ 2 ≤
      1 / (n : ℝ) + 4 / ((n : ℝ) ^ 2) *
        ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v),
          pairCorrelationTV (gibbsProb (pottsKernel d q) (SimpleGraph.pairingToSimpleGraph m) 0)
            u v := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let G := SimpleGraph.pairingToSimpleGraph m
  let μ := gibbsProb (pottsKernel d q) G 0
  let tv (u v : Fin n) := pairCorrelationTV μ u v
  have hμ : ∀ σ, (if IsProperPairingColoring m σ then
      1 / (coloringCountPairing (q := q) m : ℝ) else 0) = μ σ :=
    fun σ ↦ (gibbsProb_potts_zero_of_simpleColorable hq hm σ).symm
  have hμ_sum : ∑ σ : Fin n → Fin q, μ σ = 1 := by
    have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩; exact sum_gibbsProb (pottsKernel d q) G 0
  have hμ_nn (σ : Fin n → Fin q) : 0 ≤ μ σ := by
    rw [← hμ σ]; split_ifs <;> positivity
  simp_rw [hμ]
  have hdev (σ : Fin n → Fin q) : ((vertexSpinCount σ a : ℝ) / (n : ℝ) - 1 / (q : ℝ)) ^ 2 =
      ((n : ℝ) ^ 2)⁻¹ * ∑ u : Fin n, ∑ v : Fin n,
        ((if σ u = a then (1 : ℝ) else 0) - 1 / (q : ℝ)) *
          ((if σ v = a then (1 : ℝ) else 0) - 1 / (q : ℝ)) := by
    have hsub : (vertexSpinCount σ a : ℝ) / (n : ℝ) - 1 / (q : ℝ) =
        (n : ℝ)⁻¹ * ∑ u : Fin n, ((if σ u = a then (1 : ℝ) else 0) - 1 / (q : ℝ)) := by
      rw [vertexSpinCount, Finset.card_filter, Nat.cast_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub,
        inv_mul_eq_div, inv_mul_cancel_left₀ hn_pos.ne']
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hsub, mul_pow, inv_pow]; congr 1; rw [sq, Finset.sum_mul_sum]
  simp_rw [hdev, ← mul_assoc, mul_comm (μ _) (((n : ℝ) ^ 2)⁻¹), mul_assoc]
  rw [← Finset.mul_sum]
  have hswap : ∑ σ : Fin n → Fin q, μ σ * ∑ u : Fin n, ∑ v : Fin n,
        ((if σ u = a then (1 : ℝ) else 0) - 1 / (q : ℝ)) *
          ((if σ v = a then (1 : ℝ) else 0) - 1 / (q : ℝ)) =
      ∑ p : Fin n × Fin n, (marginal2 μ p.1 p.2 a a - 1 / (q : ℝ) ^ 2) := by
    have hflat (σ : Fin n → Fin q) : μ σ * ∑ u : Fin n, ∑ v : Fin n,
          ((if σ u = a then (1 : ℝ) else 0) - 1 / (q : ℝ)) *
            ((if σ v = a then (1 : ℝ) else 0) - 1 / (q : ℝ)) =
        ∑ p : Fin n × Fin n, μ σ * (((if σ p.1 = a then (1 : ℝ) else 0) - 1 / (q : ℝ)) *
            ((if σ p.2 = a then (1 : ℝ) else 0) - 1 / (q : ℝ))) := by
      rw [← Fintype.sum_prod_type', Finset.mul_sum]
    simp_rw [hflat]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ⟨u, v⟩ _ ↦ ?_
    have hm1u : ∑ σ : Fin n → Fin q, μ σ * (if σ u = a then (1 : ℝ) else 0) = 1 / (q : ℝ) := by
      rw [← marginal1_gibbsProb_potts_zero (d := d) hq G u a, marginal1, Finset.sum_filter]
      exact Finset.sum_congr rfl fun σ _ ↦ by by_cases h : σ u = a <;> simp [h, μ]
    have hm1v : ∑ σ : Fin n → Fin q, μ σ * (if σ v = a then (1 : ℝ) else 0) = 1 / (q : ℝ) := by
      rw [← marginal1_gibbsProb_potts_zero (d := d) hq G v a, marginal1, Finset.sum_filter]
      exact Finset.sum_congr rfl fun σ _ ↦ by by_cases h : σ v = a <;> simp [h, μ]
    have hm2 : ∑ σ : Fin n → Fin q, μ σ *
        ((if σ u = a then (1 : ℝ) else 0) * (if σ v = a then (1 : ℝ) else 0)) =
        marginal2 μ u v a a := by
      rw [marginal2, Finset.sum_filter]
      exact Finset.sum_congr rfl fun σ _ ↦ by
        by_cases h1 : σ u = a <;> by_cases h2 : σ v = a <;> simp [h1, h2]
    calc ∑ σ : Fin n → Fin q, μ σ * (((if σ u = a then (1 : ℝ) else 0) - 1 / (q : ℝ)) *
            ((if σ v = a then (1 : ℝ) else 0) - 1 / (q : ℝ)))
        = (∑ σ, μ σ * ((if σ u = a then (1 : ℝ) else 0) * (if σ v = a then (1 : ℝ) else 0))) -
            1 / (q : ℝ) * (∑ σ, μ σ * (if σ u = a then (1 : ℝ) else 0)) -
            1 / (q : ℝ) * (∑ σ, μ σ * (if σ v = a then (1 : ℝ) else 0)) +
            (1 / (q : ℝ) ^ 2) * (∑ σ, μ σ) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = marginal2 μ u v a a - 1 / (q : ℝ) ^ 2 := by rw [hm2, hm1u, hm1v, hμ_sum]; ring
  rw [hswap]
  have hsplit : ∑ p : Fin n × Fin n, (marginal2 μ p.1 p.2 a a - 1 / (q : ℝ) ^ 2) ≤
      (n : ℝ) + 4 * ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v), tv u v := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n × Fin n))
      (fun p ↦ p.1 = p.2)]
    have hdiag : ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 = p.2),
        (marginal2 μ p.1 p.2 a a - 1 / (q : ℝ) ^ 2) ≤ (n : ℝ) := by
      refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun p _ ↦ ?_).trans ?_
      · have hle1 : marginal2 μ p.1 p.2 a a ≤ 1 := by
          rw [marginal2, ← hμ_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun σ _ _ ↦ hμ_nn σ
        linarith [show (0 : ℝ) ≤ 1 / (q : ℝ) ^ 2 by positivity]
      · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard : #((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 = p.2) = n := by
          rw [show (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) =
              Finset.univ.image (fun u : Fin n ↦ (u, u)) by
            ext ⟨u, v⟩; simp [eq_comm],
            Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
            Finset.card_univ, Fintype.card_fin]
        rw [hcard]
    have hoff : ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ ¬ p.1 = p.2),
        (marginal2 μ p.1 p.2 a a - 1 / (q : ℝ) ^ 2) ≤
        4 * ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v), tv u v := by
      have hpt (u v : Fin n) : marginal2 μ u v a a - 1 / (q : ℝ) ^ 2 ≤ 2 * tv u v := by
        have hm1 : marginal1 μ u a * marginal1 μ v a = 1 / (q : ℝ) ^ 2 := by
          rw [marginal1_gibbsProb_potts_zero hq G, marginal1_gibbsProb_potts_zero hq G]; ring
        rw [← hm1]; refine (le_abs_self _).trans ?_
        rw [show 2 * tv u v = ∑ r : Fin q × Fin q,
            |marginal2 μ u v r.1 r.2 - marginal1 μ u r.1 * marginal1 μ v r.2| by
          dsimp only [tv, pairCorrelationTV, tvDist]; ring]
        exact Finset.single_le_sum (f := fun r : Fin q × Fin q ↦
          |marginal2 μ u v r.1 r.2 - marginal1 μ u r.1 * marginal1 μ v r.2|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (a, a))
      calc _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≠ p.2),
              2 * tv p.1 p.2 := Finset.sum_le_sum fun p _ ↦ hpt p.1 p.2
        _ = 2 * ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≠ p.2),
              tv p.1 p.2 := (Finset.mul_sum _ _ _).symm
        _ = 4 * ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v), tv u v := by
            rw [sum_pairCorrelationTV_offDiag]; ring
    linarith
  calc ((n : ℝ) ^ 2)⁻¹ * ∑ p : Fin n × Fin n, (marginal2 μ p.1 p.2 a a - 1 / (q : ℝ) ^ 2)
      ≤ ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) + 4 * ∑ u : Fin n,
          ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v), tv u v) := by gcongr
    _ = 1 / (n : ℝ) + 4 / ((n : ℝ) ^ 2) *
          ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v), tv u v := by
        field_simp [hn_pos.ne']

/-- Under `quenchedColoringMeasure d n q`, the `L²` distance of `n_a(σ)/n` from `1/q` is bounded
by `1 / n + 4 / pcol * avgPairTV (pottsKernel d q) d n 0`. -/
theorem vertexSpinCount_l2_le {d n q : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hne : (simpleColorablePairingsFinset d n q).Nonempty) (a : Fin q) :
    let pcol := (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | 0 < (canonicalPartitionFn (pottsKernel d q) G 0).re}
    ∫ p, ((vertexSpinCount p.2 a : ℝ) / (n : ℝ) - 1 / (q : ℝ)) ^ 2
        ∂quenchedColoringMeasure d n q ≤
      1 / (n : ℝ) + 4 / pcol * avgPairTV (pottsKernel d q) d n 0 := by
  intro pcol
  set SC := simpleColorablePairingsFinset d n q; set SP := simplePairingsFinset d n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSC_pos : (0 : ℝ) < (#SC : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hSP_pos : (0 : ℝ) < (#SP : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hne.card_pos (Finset.card_le_card (Finset.filter_subset _ _)))
  have hpcol_eq : pcol = (#SC : ℝ) / (#SP : ℝ) := by
    classical
    dsimp only [pcol]; rw [rrgMeasure_real_eq_card_simplePairings]
    congr 1; exact congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (by
      ext m; simp only [Finset.mem_filter, Set.mem_ofPred_eq, SC, simpleColorablePairingsFinset]
      exact and_congr_right fun hm ↦ by
        rw [← coloringCountPairing_eq_canonical_re hq (Finset.mem_filter.mp hm).2]
        exact Nat.cast_pos))
  let tv (m : RegPairing d n) (u v : Fin n) :=
    pairCorrelationTV (gibbsProb (pottsKernel d q) (SimpleGraph.pairingToSimpleGraph m) 0) u v
  rw [integral_quenchedColoringMeasure, Fintype.sum_prod_type]
  have houter : ∑ m : RegPairing d n, ∑ σ : Fin n → Fin q, quenchedColoringPMF d n q (m, σ) *
        ((vertexSpinCount σ a : ℝ) / (n : ℝ) - 1 / (q : ℝ)) ^ 2 =
      (#SC : ℝ)⁻¹ * ∑ m ∈ SC, ∑ σ : Fin n → Fin q,
        (if IsProperPairingColoring m σ then 1 / (coloringCountPairing (q := q) m : ℝ) else 0) *
          ((vertexSpinCount σ a : ℝ) / (n : ℝ) - 1 / (q : ℝ)) ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ SC) (fun m _ hm ↦ Finset.sum_eq_zero fun σ _ ↦ by
      simp [quenchedColoringPMF, SC, hm]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
      by_cases hσ : IsProperPairingColoring m σ <;> simp [quenchedColoringPMF, SC, hm, hσ]; ring
  rw [houter]
  have htv_eq : ∑ m ∈ SP, ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v),
        tv m u v = (#SP : ℝ) * (n : ℝ) ^ 2 * avgPairTV (pottsKernel d q) d n 0 := by
    rw [avgPairTV]
    have havg : ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v),
          ∫ G, pairCorrelationTV (gibbsProb (pottsKernel d q) G 0) u v ∂rrgMeasure d n =
        (#SP : ℝ)⁻¹ * ∑ m ∈ SP, ∑ u : Fin n,
          ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v), tv m u v := by
      simp_rw [integral_rrgMeasure_eq_avg_simplePairings, ← Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [havg, ← mul_assoc, mul_assoc (#SP : ℝ), mul_one_div_cancel (pow_ne_zero 2 hn_pos.ne'),
      mul_one, mul_inv_cancel_left₀ hSP_pos.ne']
  have hsum_le : ∑ m ∈ SC, ∑ σ : Fin n → Fin q,
        (if IsProperPairingColoring m σ then 1 / (coloringCountPairing (q := q) m : ℝ) else 0) *
          ((vertexSpinCount σ a : ℝ) / (n : ℝ) - 1 / (q : ℝ)) ^ 2 ≤
      (#SC : ℝ) * (1 / (n : ℝ)) + 4 / ((n : ℝ) ^ 2) *
        ((#SP : ℝ) * (n : ℝ) ^ 2 * avgPairTV (pottsKernel d q) d n 0) := by
    calc _ ≤ ∑ m ∈ SC, (1 / (n : ℝ) + 4 / ((n : ℝ) ^ 2) *
              ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v), tv m u v) :=
            Finset.sum_le_sum fun m hm ↦ vertexSpinCount_l2_per_graph hq hn a hm
      _ = (#SC : ℝ) * (1 / (n : ℝ)) + 4 / ((n : ℝ) ^ 2) * ∑ m ∈ SC,
            ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v), tv m u v := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ (#SC : ℝ) * (1 / (n : ℝ)) + 4 / ((n : ℝ) ^ 2) * ∑ m ∈ SP,
            ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v), tv m u v := by
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
                  unfold tv pairCorrelationTV tvDist
                  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
              (by positivity))
      _ = _ := by rw [htv_eq]
  calc (#SC : ℝ)⁻¹ * _ ≤ (#SC : ℝ)⁻¹ * ((#SC : ℝ) * (1 / (n : ℝ)) + 4 / ((n : ℝ) ^ 2) *
          ((#SP : ℝ) * (n : ℝ) ^ 2 * avgPairTV (pottsKernel d q) d n 0)) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hSC_pos.le)
    _ = 1 / (n : ℝ) + 4 / pcol * avgPairTV (pottsKernel d q) d n 0 := by
        rw [hpcol_eq]
        generalize (#SC : ℝ) = cSC at hSC_pos ⊢; generalize (#SP : ℝ) = cSP at hSP_pos ⊢
        generalize avgPairTV (pottsKernel d q) d n 0 = A
        field_simp [hSC_pos.ne', hSP_pos.ne', hn_pos.ne']

/-- Under `IsColorableWHP` and `IsReplicaSymmetric`, `𝔼_{ℙ_col}[(n_a(σ)/n - 1/q)²] → 0`. -/
theorem vertexSpinCount_l2_tendsto_zero {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hcol : IsColorableWHP d q) (hrs : IsReplicaSymmetric (pottsKernel d q) d 0) (a : Fin q) :
    Tendsto (fun n ↦ ∫ p, ((vertexSpinCount p.2 a : ℝ) / (n : ℝ) - 1 / (q : ℝ)) ^ 2
        ∂quenchedColoringMeasure d n q) (admissibleFilter d) (𝓝 0) := by
  obtain ⟨cstar, hcstar, hcp⟩ := exists_simpleColorableProb_lower hd (by omega) hcol
  have hnn (n : ℕ) : 0 ≤ ∫ p, ((vertexSpinCount p.2 a : ℝ) / (n : ℝ) - 1 / (q : ℝ)) ^ 2
      ∂quenchedColoringMeasure d n q := by
    rw [integral_quenchedColoringMeasure]
    exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (quenchedColoringPMF_nonneg d n q p) (sq_nonneg _)
  have hub : ∀ᶠ n in admissibleFilter d,
      ∫ p, ((vertexSpinCount p.2 a : ℝ) / (n : ℝ) - 1 / (q : ℝ)) ^ 2
        ∂quenchedColoringMeasure d n q ≤
      1 / (n : ℝ) + 8 * avgPairTV (pottsKernel d q) d n 0 := by
    filter_upwards [hcp, hcol.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 1)] with n hcn hpcol hn1
    have hne : (simpleColorablePairingsFinset d n q).Nonempty := Finset.card_pos.mp (by
      have hpos : 0 < (#(simpleColorablePairingsFinset d n q) : ℝ) /
          (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ) :=
        lt_of_lt_of_le hcstar (simpleColorableProb_eq_div d n q ▸ hcn)
      by_contra h0; push Not at h0; simp [Nat.eq_zero_of_le_zero h0] at hpos)
    have hdiv : 4 / (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) | 0 < (canonicalPartitionFn (pottsKernel d q) G 0).re} ≤ 8 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < _)]; linarith
    exact (vertexSpinCount_l2_le (by omega) hn1 hne a).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hdiv avgPairTV_potts_zero_nonneg))
  have ht1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) (admissibleFilter d) (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mono_left inf_le_left
  exact squeeze_zero' (Eventually.of_forall hnn) hub
    (by simpa using ht1.add (by simpa using hrs.2.const_mul 8))

end VertexConcentration

/-! ### 2. Switch Potential and Vanishing Determinantal Residual -/

section SwitchPotential

/-- Empirical oriented edge-color frequency `Q_{ab}(m, σ) = E_{ab}(σ, m) / (d * n)`. -/
@[expose] noncomputable def edgeColorFreq {d n q : ℕ} (m : RegPairing d n) (σ : Fin n → Fin q)
    (a b : Fin q) : ℝ :=
  (halfEdgeEdgeCount (fun h ↦ σ h.1) m a b : ℝ) / ((d * n : ℕ) : ℝ)

/-- Edge-color potential `Ψ_δ(m, σ) = (S/2) ∑_{a,b} (Q_{ab} + δ) log(Q_{ab} + δ)`
(Step 2 of Lemma B.2). -/
@[expose] noncomputable def edgePotential {d n q : ℕ} (δ : ℝ)
    (p : RegPairing d n × (Fin n → Fin q)) : ℝ :=
  ((d * n : ℕ) : ℝ) / 2 * ∑ a : Fin q, ∑ b : Fin q,
    (edgeColorFreq p.1 p.2 a b + δ) * Real.log (edgeColorFreq p.1 p.2 a b + δ)

/-- Determinantal residual `R(Q) = ∑_{a,b,c,e distinct} (√(Q_{ab} Q_{ce}) - √(Q_{ae} Q_{cb}))²`. -/
@[expose] noncomputable def edgeDetResidual {q : ℕ} (Q : Fin q → Fin q → ℝ) : ℝ :=
  ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ e : Fin q,
    if a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e then
      (Real.sqrt (Q a b * Q c e) - Real.sqrt (Q a e * Q c b)) ^ 2
    else 0

/-- Convexity bounds for `(u + t) log(u + t) - u log u` (`0 < u`, `0 < u + t`). -/
theorem xlogx_step_bounds {u t : ℝ} (hu : 0 < u) (hut : 0 < u + t) :
    t * (Real.log u + 1) ≤ (u + t) * Real.log (u + t) - u * Real.log u ∧
      (u + t) * Real.log (u + t) - u * Real.log u ≤ t * (Real.log u + 1) + t ^ 2 / u := by
  have h1 : Real.log ((u + t) / u) ≤ t / u := by
    have := Real.log_le_sub_one_of_pos (div_pos hut hu)
    rwa [show (u + t) / u - 1 = t / u by field_simp [hu.ne']; ring] at this
  have h2 : Real.log (u / (u + t)) ≤ -t / (u + t) := by
    have := Real.log_le_sub_one_of_pos (div_pos hu hut)
    rwa [show u / (u + t) - 1 = -t / (u + t) by field_simp [hut.ne']; ring] at this
  rw [Real.log_div hut.ne' hu.ne'] at h1
  rw [Real.log_div hu.ne' hut.ne'] at h2
  have hm1 := mul_le_mul_of_nonneg_left h1 hut.le
  have hm2 := mul_le_mul_of_nonneg_left h2 hut.le
  have hr1 : (u + t) * (t / u) = t + t ^ 2 / u := by field_simp [hu.ne']
  have hr2 : (u + t) * (-t / (u + t)) = -t := by field_simp [hut.ne']
  rw [hr1] at hm1; rw [hr2] at hm2; constructor <;> linarith

private lemma sub_mul_log_div_ge_four_sq_sqrt {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    4 * (Real.sqrt u - Real.sqrt v) ^ 2 ≤ (u - v) * Real.log (u / v) := by
  have haux : ∀ t : ℝ, 1 ≤ t → 2 * (t - 1) ≤ (t + 1) * Real.log t := fun t ht ↦ by
    let g (x : ℝ) : ℝ := (x + 1) * Real.log x - 2 * (x - 1)
    have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (Real.log x - (1 - x⁻¹)) x := fun x hx ↦ by
      have hx0 : x ≠ 0 := ne_of_gt hx
      have h1 : HasDerivAt (fun y ↦ y + 1) 1 x := (hasDerivAt_id x).add_const 1
      have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
      have h3 : HasDerivAt (fun y ↦ 2 * (y - 1)) 2 x := by
        simpa using ((hasDerivAt_id x).sub_const 1).const_mul 2
      convert (h1.mul h2).sub h3 using 1; field_simp [hx0]; ring
    have hmono : MonotoneOn g (Set.Ici 1) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
      (fun x hx ↦ (hderiv x (lt_of_lt_of_le zero_lt_one hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (lt_of_lt_of_le zero_lt_one (interior_subset hx))).hasDerivWithinAt)
      (fun x hx ↦ by
        have hx0 : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one (interior_subset hx)
        have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
        rw [Real.log_inv] at hlog; linarith)
    have hg1 : g 1 = 0 := by simp [g]
    have := hmono Set.self_mem_Ici ht ht; dsimp only [g] at this; linarith
  have hmain : ∀ x y : ℝ, 0 < x → 0 < y → y ≤ x →
      4 * (Real.sqrt x - Real.sqrt y) ^ 2 ≤ (x - y) * Real.log (x / y) := fun x y hx hy hxy ↦ by
    set t := Real.sqrt (x / y)
    have ht1 : 1 ≤ t := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt ((one_le_div hy).mpr hxy)
    have ht_pos : 0 < t := by linarith
    have ht2 : t ^ 2 = x / y := Real.sq_sqrt (div_pos hx hy).le
    have hlog : Real.log (x / y) = 2 * Real.log t := by
      rw [← ht2, Real.log_pow]; norm_num
    have hcore := haux t ht1
    have hmul := mul_le_mul_of_nonneg_left hcore (show 0 ≤ 2 * y * (t - 1) by nlinarith)
    have hdiff : x - y = y * (t - 1) * (t + 1) := by
      have : x = y * t ^ 2 := by rw [ht2]; field_simp [hy.ne']
      linarith
    have hsq : (Real.sqrt x - Real.sqrt y) ^ 2 = y * (t - 1) ^ 2 := by
      have : Real.sqrt x = t * Real.sqrt y := by
        rw [show t = Real.sqrt x / Real.sqrt y from Real.sqrt_div hx.le y]
        field_simp [(Real.sqrt_pos.mpr hy).ne']
      rw [this]; nlinarith [Real.sq_sqrt hy.le]
    rw [hsq, hdiff, hlog]; linarith
  rcases le_total v u with hvu | huv
  · exact hmain u v hu hv hvu
  · have h := hmain v u hv hu huv
    rw [show (u - v) * Real.log (u / v) = (v - u) * Real.log (v / u) by
      rw [Real.log_div hu.ne' hv.ne', Real.log_div hv.ne' hu.ne']; ring,
      show (Real.sqrt u - Real.sqrt v) ^ 2 = (Real.sqrt v - Real.sqrt u) ^ 2 by ring]
    exact h

/-- Symmetry of oriented edge-type counts `E_{ab} = E_{ba}` for any pairing `m`. -/
theorem halfEdgeEdgeCount_symm {d n q : ℕ} {m : RegPairing d n} (hm : SimpleGraph.IsPairing m)
    (σ : Fin n → Fin q) (a b : Fin q) :
    halfEdgeEdgeCount (fun h ↦ σ h.1) m a b = halfEdgeEdgeCount (fun h ↦ σ h.1) m b a :=
  Finset.card_bij (fun x _ ↦ m x)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.2,
      by rw [hm.apply_apply]; exact (Finset.mem_filter.mp hx).2.1⟩)
    (fun _ _ _ _ h ↦ m.injective h)
    (fun y hy ↦ ⟨m y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.2,
      by rw [hm.apply_apply]; exact (Finset.mem_filter.mp hy).2.1⟩, hm.apply_apply y⟩)

private lemma halfEdgeEdgeCount_colorSwitchStep_unchanged {d n q : ℕ} {m : RegPairing d n}
    (hm : SimpleGraph.IsPairing m) {σ : Fin n → Fin q} (hprop : IsProperPairingColoring m σ)
    {i j : RegHalfEdge d n}
    (hnd : ¬ (σ i.1 ≠ σ (m i).1 ∧ σ i.1 ≠ σ j.1 ∧ σ i.1 ≠ σ (m j).1 ∧
      σ (m i).1 ≠ σ j.1 ∧ σ (m i).1 ≠ σ (m j).1 ∧ σ j.1 ≠ σ (m j).1)) :
    halfEdgeEdgeCount (fun h ↦ σ h.1) (colorSwitchStep m σ i j) =
      halfEdgeEdgeCount (fun h ↦ σ h.1) m := by
  by_cases hacc : IsProperPairingColoring (switchPairing m i j) σ
  · rw [colorSwitchStep, ite_eq_left hacc]
    by_cases hmi : m i = j
    · rw [switchPairing_eq_self_of_apply hm hmi]
    obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := switchPairing_apply hm hmi
    have hab : σ i.1 ≠ σ (m i).1 := hprop i
    have hce : σ j.1 ≠ σ (m j).1 := hprop j
    have hae : σ i.1 ≠ σ (m j).1 := by simpa [ha1] using hacc i
    have hcb : σ j.1 ≠ σ (m i).1 := by simpa [ha2] using hacc j
    have hor : σ i.1 = σ j.1 ∨ σ (m i).1 = σ (m j).1 := by tauto
    have hby_swap : ∀ (ψ : Equiv.Perm (RegHalfEdge d n)),
        (∀ x, σ (ψ x).1 = σ x.1) → (∀ x, σ (switchPairing m i j (ψ x)).1 = σ (m x).1) →
        halfEdgeEdgeCount (fun h ↦ σ h.1) (switchPairing m i j) =
          halfEdgeEdgeCount (fun h ↦ σ h.1) m := fun ψ h1 h2 ↦ by
      funext r s
      exact (Finset.card_bij (fun x _ ↦ ψ x)
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (h1 x).trans (Finset.mem_filter.mp hx).2.1, (h2 x).trans (Finset.mem_filter.mp hx).2.2⟩)
        (fun _ _ _ _ h ↦ ψ.injective h)
        (fun y hy ↦ ⟨ψ.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by dsimp only; rw [← h1 (ψ.symm y), ψ.apply_symm_apply]
             exact (Finset.mem_filter.mp hy).2.1,
          by dsimp only; rw [← h2 (ψ.symm y), ψ.apply_symm_apply]
             exact (Finset.mem_filter.mp hy).2.2⟩,
          ψ.apply_symm_apply y⟩)).symm
    rcases hor with hac | hbe
    · refine hby_swap (Equiv.swap i j) (fun x ↦ ?_) (fun x ↦ ?_)
      · by_cases hx1 : x = i; · simp [hx1, hac]
        by_cases hx2 : x = j; · simp [hx2, hac]
        simp [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
      · by_cases hx1 : x = i; · simp [hx1, ha2]
        by_cases hx2 : x = j; · simp [hx2, ha1]
        by_cases hx3 : x = m i
        · rw [hx3, Equiv.swap_apply_of_ne_of_ne (hm.apply_ne i) hmi, ha3, hm.apply_apply]
          exact hac.symm
        by_cases hx4 : x = m j
        · have hmj_i : m j ≠ i := fun h ↦ hmi (by rw [← h, hm.apply_apply])
          rw [hx4, Equiv.swap_apply_of_ne_of_ne hmj_i (hm.apply_ne j), ha4, hm.apply_apply]
          exact hac
        rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2, ha5 x hx1 hx2 hx3 hx4]
    · refine hby_swap (Equiv.swap (m i) (m j)) (fun x ↦ ?_) (fun x ↦ ?_)
      · by_cases hx3 : x = m i; · simp [hx3, hbe]
        by_cases hx4 : x = m j; · simp [hx4, hbe]
        simp [Equiv.swap_apply_of_ne_of_ne hx3 hx4]
      · have hmj_i : m j ≠ i := fun h ↦ hmi (by rw [← h, hm.apply_apply])
        by_cases hx1 : x = i
        · rw [hx1, Equiv.swap_apply_of_ne_of_ne (Ne.symm (hm.apply_ne i)) (Ne.symm hmj_i), ha1]
          exact hbe.symm
        by_cases hx2 : x = j
        · rw [hx2, Equiv.swap_apply_of_ne_of_ne (Ne.symm hmi) (Ne.symm (hm.apply_ne j)), ha2]
          exact hbe
        by_cases hx3 : x = m i; · simp [hx3, ha4, hm.apply_apply]
        by_cases hx4 : x = m j; · simp [hx4, ha3, hm.apply_apply]
        rw [Equiv.swap_apply_of_ne_of_ne hx3 hx4, ha5 x hx1 hx2 hx3 hx4]
  · rw [colorSwitchStep, ite_eq_right hacc]

private lemma edgePotential_switch_distinct {d n q : ℕ} {m : RegPairing d n}
    (hm : SimpleGraph.IsPairing m) {σ : Fin n → Fin q} (hprop : IsProperPairingColoring m σ)
    {i j : RegHalfEdge d n} {δ : ℝ}
    (hdist : σ i.1 ≠ σ (m i).1 ∧ σ i.1 ≠ σ j.1 ∧ σ i.1 ≠ σ (m j).1 ∧
      σ (m i).1 ≠ σ j.1 ∧ σ (m i).1 ≠ σ (m j).1 ∧ σ j.1 ≠ σ (m j).1) :
    let a := σ i.1; let b := σ (m i).1; let c := σ j.1; let e := σ (m j).1
    let S : ℝ := ((d * n : ℕ) : ℝ)
    let Q := edgeColorFreq m σ
    colorSwitchStep m σ i j = switchPairing m i j ∧
      edgePotential δ (colorSwitchStep m σ i j, σ) - edgePotential δ (m, σ) =
        S * (((Q a b - 1 / S + δ) * Real.log (Q a b - 1 / S + δ) -
              (Q a b + δ) * Real.log (Q a b + δ)) +
            ((Q c e - 1 / S + δ) * Real.log (Q c e - 1 / S + δ) -
              (Q c e + δ) * Real.log (Q c e + δ)) +
            ((Q a e + 1 / S + δ) * Real.log (Q a e + 1 / S + δ) -
              (Q a e + δ) * Real.log (Q a e + δ)) +
            ((Q c b + 1 / S + δ) * Real.log (Q c b + 1 / S + δ) -
              (Q c b + δ) * Real.log (Q c b + δ))) := by
  intro a b c e S Q
  rcases hdist with ⟨hab, hac, hae, hbc, hbe, hce⟩
  have hij : i ≠ j := fun h ↦ hac (congrArg (fun x ↦ σ x.1) h)
  have hmi_j : m i ≠ j := fun h ↦ hbc (congrArg (fun x ↦ σ x.1) h)
  have hmj_i : m j ≠ i := fun h ↦ hae (congrArg (fun x ↦ σ x.1) h).symm
  have hmi_mj : m i ≠ m j := fun h ↦ hbe (congrArg (fun x ↦ σ x.1) h)
  obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := switchPairing_apply hm hmi_j
  have hacc : IsProperPairingColoring (switchPairing m i j) σ := fun x ↦ by
    by_cases hx1 : x = i; · subst hx1; rw [ha1]; exact hae
    by_cases hx2 : x = j; · subst hx2; rw [ha2]; exact hbc.symm
    by_cases hx3 : x = m i; · subst hx3; rw [ha3]; exact hbc
    by_cases hx4 : x = m j; · subst hx4; rw [ha4]; exact hae.symm
    rw [ha5 x hx1 hx2 hx3 hx4]; exact hprop x
  have hstep : colorSwitchStep m σ i j = switchPairing m i j := by simp [colorSwitchStep, hacc]
  refine ⟨hstep, ?_⟩
  rw [hstep]
  let m' := switchPairing m i j
  let B : Finset (RegHalfEdge d n) := {i, j, m i, m j}
  have hQdiff (r s : Fin q) : edgeColorFreq m' σ r s - Q r s =
      ((if a = r ∧ e = s then (1 : ℝ) else 0) + (if e = r ∧ a = s then 1 else 0) +
       (if c = r ∧ b = s then 1 else 0) + (if b = r ∧ c = s then 1 else 0) -
       (if a = r ∧ b = s then 1 else 0) - (if b = r ∧ a = s then 1 else 0) -
       (if c = r ∧ e = s then 1 else 0) - (if e = r ∧ c = s then 1 else 0)) / S := by
    dsimp only [Q, edgeColorFreq, halfEdgeEdgeCount]
    rw [← sub_div]; congr 1
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sdiff (Finset.subset_univ B),
      Finset.sum_eq_zero (fun x hx ↦ by
        have hnx := (Finset.mem_sdiff.mp hx).2
        simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or] at hnx
        rw [ha5 x hnx.1 hnx.2.1 hnx.2.2.1 hnx.2.2.2, sub_self]), zero_add]
    have hi_ne : i ∉ ({j, m i, m j} : Finset _) := by simp [hij, (hm.apply_ne i).symm, hmj_i.symm]
    have hj_ne : j ∉ ({m i, m j} : Finset _) := by simp [hmi_j.symm, (hm.apply_ne j).symm]
    have hmi_ne : m i ∉ ({m j} : Finset _) := by simp [hmi_mj]
    simp only [B, Finset.sum_insert hi_ne, Finset.sum_insert hj_ne, Finset.sum_insert hmi_ne,
      Finset.sum_singleton, m', ha1, ha2, ha3, ha4, hm.apply_apply]
    dsimp only [a, b, c, e]; ring
  let hδf (x : ℝ) : ℝ := (x + δ) * Real.log (x + δ)
  have hQsymm (r s : Fin q) : Q r s = Q s r := by
    dsimp only [Q, edgeColorFreq]; rw [halfEdgeEdgeCount_symm hm σ r s]
  let P8 : Finset (Fin q × Fin q) :=
    {(a, b), (b, a), (c, e), (e, c), (a, e), (e, a), (c, b), (b, c)}
  have hdiff_sum : (∑ r : Fin q, ∑ s : Fin q, (hδf (edgeColorFreq m' σ r s) - hδf (Q r s))) =
      ∑ p ∈ P8, (hδf (edgeColorFreq m' σ p.1 p.2) - hδf (Q p.1 p.2)) := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_subset (Finset.subset_univ P8)]
    intro ⟨r, s⟩ _ hp
    simp only [P8, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hp
    have hne (x y : Fin q) (h : ¬ (r = x ∧ s = y)) : (if x = r ∧ y = s then (1 : ℝ) else 0) = 0 :=
      ite_eq_right fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩
    have h0 : edgeColorFreq m' σ r s - Q r s = 0 := by
      rw [hQdiff r s, hne a e hp.2.2.2.2.1, hne e a hp.2.2.2.2.2.1, hne c b hp.2.2.2.2.2.2.1,
        hne b c hp.2.2.2.2.2.2.2, hne a b hp.1, hne b a hp.2.1, hne c e hp.2.2.1,
        hne e c hp.2.2.2.1]; ring
    rw [sub_eq_zero.mp h0, sub_self]
  have h0_at {x y r s : Fin q} (h : x ≠ r ∨ y ≠ s) :
      (if x = r ∧ y = s then (1 : ℝ) else 0) = 0 :=
    ite_eq_right fun ⟨h1, h2⟩ ↦ h.elim (· h1) (· h2)
  have h1_at {x y : Fin q} : (if x = x ∧ y = y then (1 : ℝ) else 0) = 1 :=
    ite_eq_left ⟨rfl, rfl⟩
  have heq_ab : edgeColorFreq m' σ a b = Q a b - 1 / S := by
    have := hQdiff a b
    rw [h0_at (Or.inr hbe.symm), h0_at (Or.inl hae.symm), h0_at (Or.inl hac.symm),
      h0_at (Or.inl hab.symm), h1_at, h0_at (Or.inl hab.symm), h0_at (Or.inl hac.symm),
      h0_at (Or.inl hae.symm)] at this; rw [sub_eq_iff_eq_add.mp this]; ring
  have heq_ba : edgeColorFreq m' σ b a = Q a b - 1 / S := by
    have := hQdiff b a
    rw [h0_at (Or.inl hab), h0_at (Or.inl hbe.symm), h0_at (Or.inl hbc.symm),
      h0_at (Or.inr hac.symm), h0_at (Or.inl hab), h1_at, h0_at (Or.inl hbc.symm),
      h0_at (Or.inl hbe.symm), hQsymm b a] at this; rw [sub_eq_iff_eq_add.mp this]; ring
  have heq_ce : edgeColorFreq m' σ c e = Q c e - 1 / S := by
    have := hQdiff c e
    rw [h0_at (Or.inl hac), h0_at (Or.inl hce.symm), h0_at (Or.inr hbe),
      h0_at (Or.inl hbc), h0_at (Or.inl hac), h0_at (Or.inl hbc), h1_at,
      h0_at (Or.inl hce.symm)] at this; rw [sub_eq_iff_eq_add.mp this]; ring
  have heq_ec : edgeColorFreq m' σ e c = Q c e - 1 / S := by
    have := hQdiff e c
    rw [h0_at (Or.inl hae), h0_at (Or.inr hac), h0_at (Or.inl hce),
      h0_at (Or.inl hbe), h0_at (Or.inl hae), h0_at (Or.inl hbe), h0_at (Or.inl hce),
      h1_at, hQsymm e c] at this; rw [sub_eq_iff_eq_add.mp this]; ring
  have heq_ae : edgeColorFreq m' σ a e = Q a e + 1 / S := by
    have := hQdiff a e
    rw [h1_at, h0_at (Or.inl hae.symm), h0_at (Or.inl hac.symm), h0_at (Or.inl hab.symm),
      h0_at (Or.inr hbe), h0_at (Or.inl hab.symm), h0_at (Or.inl hac.symm),
      h0_at (Or.inl hae.symm)] at this; rw [sub_eq_iff_eq_add.mp this]; ring
  have heq_ea : edgeColorFreq m' σ e a = Q a e + 1 / S := by
    have := hQdiff e a
    rw [h0_at (Or.inl hae), h1_at, h0_at (Or.inl hce), h0_at (Or.inl hbe),
      h0_at (Or.inl hae), h0_at (Or.inl hbe), h0_at (Or.inl hce), h0_at (Or.inr hac.symm),
      hQsymm e a] at this; rw [sub_eq_iff_eq_add.mp this]; ring
  have heq_cb : edgeColorFreq m' σ c b = Q c b + 1 / S := by
    have := hQdiff c b
    rw [h0_at (Or.inl hac), h0_at (Or.inl hce.symm), h1_at, h0_at (Or.inl hbc),
      h0_at (Or.inl hac), h0_at (Or.inl hbc), h0_at (Or.inr hbe.symm),
      h0_at (Or.inl hce.symm)] at this; rw [sub_eq_iff_eq_add.mp this]; ring
  have heq_bc : edgeColorFreq m' σ b c = Q c b + 1 / S := by
    have := hQdiff b c
    rw [h0_at (Or.inl hab), h0_at (Or.inl hbe.symm), h0_at (Or.inl hbc.symm), h1_at,
      h0_at (Or.inl hab), h0_at (Or.inr hac), h0_at (Or.inl hbc.symm), h0_at (Or.inl hbe.symm),
      hQsymm b c] at this; rw [sub_eq_iff_eq_add.mp this]; ring
  rw [edgePotential, edgePotential, ← mul_sub, ← Finset.sum_sub_distrib]
  have hinner : (∑ r : Fin q, ((∑ s : Fin q, hδf (edgeColorFreq m' σ r s)) -
      ∑ s : Fin q, hδf (Q r s))) =
      ∑ r : Fin q, ∑ s : Fin q, (hδf (edgeColorFreq m' σ r s) - hδf (Q r s)) :=
    Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_sub_distrib _ _).symm
  change S / 2 * (∑ r : Fin q, ((∑ s : Fin q, hδf (edgeColorFreq m' σ r s)) -
      ∑ s : Fin q, hδf (Q r s))) = _
  rw [hinner, hdiff_sum]
  have hab' : a ≠ b := hab; have hac' : a ≠ c := hac; have hae' : a ≠ e := hae
  have hbc' : b ≠ c := hbc; have hbe' : b ≠ e := hbe; have hce' : c ≠ e := hce
  have hp1 : (a, b) ∉ ({(b, a), (c, e), (e, c), (a, e), (e, a), (c, b), (b, c)} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
    exact ⟨fun h _ ↦ hab' h, fun h _ ↦ hac' h, fun h _ ↦ hae' h, fun _ h ↦ hbe' h,
      fun h _ ↦ hae' h, fun h _ ↦ hac' h, fun h _ ↦ hab' h⟩
  have hp2 : (b, a) ∉ ({(c, e), (e, c), (a, e), (e, a), (c, b), (b, c)} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
    exact ⟨fun h _ ↦ hbc' h, fun h _ ↦ hbe' h, fun h _ ↦ hab' h.symm, fun h _ ↦ hbe' h,
      fun h _ ↦ hbc' h, fun _ h ↦ hac' h⟩
  have hp3 : (c, e) ∉ ({(e, c), (a, e), (e, a), (c, b), (b, c)} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
    exact ⟨fun h _ ↦ hce' h, fun h _ ↦ hac' h.symm, fun h _ ↦ hce' h, fun _ h ↦ hbe' h.symm,
      fun h _ ↦ hbc' h.symm⟩
  have hp4 : (e, c) ∉ ({(a, e), (e, a), (c, b), (b, c)} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
    exact ⟨fun h _ ↦ hae' h.symm, fun _ h ↦ hac' h.symm,
      fun h _ ↦ hce' h.symm, fun h _ ↦ hbe' h.symm⟩
  have hp5 : (a, e) ∉ ({(e, a), (c, b), (b, c)} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
    exact ⟨fun h _ ↦ hae' h, fun h _ ↦ hac' h, fun h _ ↦ hab' h⟩
  have hp6 : (e, a) ∉ ({(c, b), (b, c)} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
    exact ⟨fun h _ ↦ hce' h.symm, fun h _ ↦ hbe' h.symm⟩
  have hp7 : (c, b) ∉ ({(b, c)} : Finset _) :=
    fun h ↦ hbc' (Prod.mk.inj (Finset.mem_singleton.mp h)).1.symm
  simp only [P8, Finset.sum_insert hp1, Finset.sum_insert hp2, Finset.sum_insert hp3,
    Finset.sum_insert hp4, Finset.sum_insert hp5, Finset.sum_insert hp6, Finset.sum_insert hp7,
    Finset.sum_singleton, heq_ab, heq_ba, heq_ce, heq_ec, heq_ae, heq_ea, heq_cb, heq_bc,
    hQsymm b a, hQsymm e c, hQsymm e a, hQsymm b c]
  dsimp only [hδf]; ring

/-- Range `0 ≤ edgeColorFreq m σ a b ≤ 1`. -/
theorem edgeColorFreq_bounds {d n q : ℕ} (m : RegPairing d n) (σ : Fin n → Fin q)
    (a b : Fin q) : 0 ≤ edgeColorFreq m σ a b ∧ edgeColorFreq m σ a b ≤ 1 := by
  refine ⟨by unfold edgeColorFreq; positivity, ?_⟩
  unfold edgeColorFreq
  by_cases h0 : d * n = 0
  · simp [h0]
  rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
  have hle : halfEdgeEdgeCount (fun h ↦ σ h.1) m a b ≤ d * n := by
    calc halfEdgeEdgeCount (fun h ↦ σ h.1) m a b
        ≤ Fintype.card (RegHalfEdge d n) := Finset.card_le_univ _
      _ = d * n := by rw [SimpleGraph.card_halfEdge]; simp [mul_comm]
  exact_mod_cast hle

private lemma edgePotential_lip {d n q : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hS : 1 ≤ d * n)
    {p : RegPairing d n × (Fin n → Fin q)} (hp : p ∈ properPairingColoringsFinset d n q)
    {qp : RegHalfEdge d n × RegHalfEdge d n} :
    |edgePotential δ (colorSwitchStep p.1 p.2 qp.1 qp.2, p.2) - edgePotential δ p| ≤
      4 * (Real.log (2 / δ) + 1 + 1 / δ) := by
  have hm := SimpleGraph.mem_pairingFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hprop := (Finset.mem_filter.mp hp).2
  set m := p.1; set σ := p.2; set i := qp.1; set j := qp.2
  by_cases hdist : σ i.1 ≠ σ (m i).1 ∧ σ i.1 ≠ σ j.1 ∧ σ i.1 ≠ σ (m j).1 ∧
      σ (m i).1 ≠ σ j.1 ∧ σ (m i).1 ≠ σ (m j).1 ∧ σ j.1 ≠ σ (m j).1
  · have hSpos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hS1 : (1 : ℝ) ≤ ((d * n : ℕ) : ℝ) := by exact_mod_cast hS
    have hstep := (edgePotential_switch_distinct hm hprop hdist (δ := δ)).2
    dsimp only at hstep; rw [hstep]
    set S : ℝ := ((d * n : ℕ) : ℝ)
    set Q := edgeColorFreq m σ
    have hterm_bd (x t : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hxt0 : 0 ≤ x + t) (ht : |t| = 1 / S) :
        |((x + t + δ) * Real.log (x + t + δ) - (x + δ) * Real.log (x + δ))| ≤
          (1 / S) * (Real.log (2 / δ) + 1 + 1 / δ) := by
      have hu : 0 < x + δ := by linarith
      have hut : 0 < x + δ + t := by linarith
      obtain ⟨hlo, hhi⟩ := xlogx_step_bounds hu hut
      rw [show x + t + δ = x + δ + t by ring]
      have hlog_bd : |Real.log (x + δ)| ≤ Real.log (2 / δ) := by
        rw [abs_le]; constructor
        · have h1 : Real.log δ ≤ Real.log (x + δ) := Real.log_le_log hδ0 (by linarith)
          have h2 : -Real.log (2 / δ) ≤ Real.log δ := by
            rw [Real.log_div (by norm_num) hδ0.ne']
            linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
          linarith
        · exact Real.log_le_log hu (by
            rw [le_div_iff₀ hδ0]; nlinarith)
      have ht2 : t ^ 2 / (x + δ) ≤ (1 / S) * (1 / δ) := by
        rw [show t ^ 2 = (1 / S) ^ 2 by rw [← sq_abs, ht]]
        calc (1 / S) ^ 2 / (x + δ) ≤ (1 / S) ^ 2 / δ := by gcongr; linarith
          _ = (1 / S) * ((1 / S) / δ) := by ring
          _ ≤ (1 / S) * (1 / δ) := by
              gcongr; rw [div_le_one hSpos]; exact hS1
      have hlin : |t * (Real.log (x + δ) + 1)| ≤ (1 / S) * (Real.log (2 / δ) + 1) := by
        rw [abs_mul, ht]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by
          rw [abs_of_pos zero_lt_one]; linarith)) (by positivity)
      rw [abs_le]; constructor
      · linarith [(abs_le.mp hlin).1, show (0 : ℝ) ≤ (1 / S) * (1 / δ) by positivity]
      · linarith [(abs_le.mp hlin).2, ht2]
    have hpos_ab : 1 / S ≤ Q (σ i.1) (σ (m i).1) := by
      dsimp only [Q, edgeColorFreq]; gcongr
      exact_mod_cast (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩ :
        1 ≤ halfEdgeEdgeCount (fun h ↦ σ h.1) m (σ i.1) (σ (m i).1))
    have hpos_ce : 1 / S ≤ Q (σ j.1) (σ (m j).1) := by
      dsimp only [Q, edgeColorFreq]; gcongr
      exact_mod_cast (Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩ :
        1 ≤ halfEdgeEdgeCount (fun h ↦ σ h.1) m (σ j.1) (σ (m j).1))
    have hb1 := hterm_bd (Q (σ i.1) (σ (m i).1)) (-(1 / S)) (edgeColorFreq_bounds m σ _ _).1
      (edgeColorFreq_bounds m σ _ _).2 (by linarith) (by rw [abs_neg, abs_of_pos (by positivity)])
    have hb2 := hterm_bd (Q (σ j.1) (σ (m j).1)) (-(1 / S)) (edgeColorFreq_bounds m σ _ _).1
      (edgeColorFreq_bounds m σ _ _).2 (by linarith) (by rw [abs_neg, abs_of_pos (by positivity)])
    have hb3 := hterm_bd (Q (σ i.1) (σ (m j).1)) (1 / S) (edgeColorFreq_bounds m σ _ _).1
      (edgeColorFreq_bounds m σ _ _).2 (by linarith [(edgeColorFreq_bounds m σ (σ i.1)
        (σ (m j).1)).1, show (0 : ℝ) < 1 / S by positivity]) (abs_of_pos (by positivity))
    have hb4 := hterm_bd (Q (σ j.1) (σ (m i).1)) (1 / S) (edgeColorFreq_bounds m σ _ _).1
      (edgeColorFreq_bounds m σ _ _).2 (by linarith [(edgeColorFreq_bounds m σ (σ j.1)
        (σ (m i).1)).1, show (0 : ℝ) < 1 / S by positivity]) (abs_of_pos (by positivity))
    simp only [sub_eq_add_neg] at hb1 hb2 hb3 hb4 ⊢
    rw [abs_mul, abs_of_pos hSpos]
    have htri := ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hb1 hb2)) hb3)) hb4))
    calc S * _ ≤ S * (4 * ((1 / S) * (Real.log (2 / δ) + 1 + 1 / δ))) := by
          gcongr; linarith
      _ = 4 * (Real.log (2 / δ) + 1 + 1 / δ) := by field_simp [hSpos.ne']
  · have heq := halfEdgeEdgeCount_colorSwitchStep_unchanged hm hprop hdist
    have hpot : edgePotential δ (colorSwitchStep m σ i j, σ) = edgePotential δ (m, σ) := by
      simp only [edgePotential, edgeColorFreq, heq]
    rw [hpot, sub_self, abs_zero]
    have hlog2 : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
    positivity

private lemma shifted_log_hellinger_lower {p1 p2 r1 r2 δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hp1 : 0 ≤ p1 ∧ p1 ≤ 1) (hp2 : 0 ≤ p2 ∧ p2 ≤ 1)
    (hr1 : 0 ≤ r1 ∧ r1 ≤ 1) (hr2 : 0 ≤ r2 ∧ r2 ≤ 1) :
    (Real.sqrt (p1 * p2) - Real.sqrt (r1 * r2)) ^ 2 - (24 * δ + 6 * δ * Real.log (2 / δ)) ≤
      (1 / 2 : ℝ) * ((p1 * p2 - r1 * r2) *
        Real.log (((p1 + δ) * (p2 + δ)) / ((r1 + δ) * (r2 + δ)))) := by
  set x := p1 * p2; set y := r1 * r2
  set u := (p1 + δ) * (p2 + δ); set v := (r1 + δ) * (r2 + δ)
  have hx0 : 0 ≤ x := mul_nonneg hp1.1 hp2.1; have hy0 : 0 ≤ y := mul_nonneg hr1.1 hr2.1
  have hu_lo : δ ^ 2 ≤ u := by nlinarith [hp1.1, hp2.1]
  have hv_lo : δ ^ 2 ≤ v := by nlinarith [hr1.1, hr2.1]
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_lo
  have hv_pos : 0 < v := lt_of_lt_of_le (by positivity) hv_lo
  have hu_hi : u ≤ 4 := by nlinarith [hp1.1, hp1.2, hp2.1, hp2.2]
  have hv_hi : v ≤ 4 := by nlinarith [hr1.1, hr1.2, hr2.1, hr2.2]
  have hux : 0 ≤ u - x ∧ u - x ≤ 3 * δ :=
    ⟨by nlinarith [hp1.1, hp2.1], by nlinarith [hp1.2, hp2.2]⟩
  have hvy : 0 ≤ v - y ∧ v - y ≤ 3 * δ :=
    ⟨by nlinarith [hr1.1, hr2.1], by nlinarith [hr1.2, hr2.2]⟩
  have hlog_uv : |Real.log (u / v)| ≤ 2 * Real.log (2 / δ) := by
    have h1 : (δ / 2) ^ 2 ≤ u / v := (le_div_iff₀ hv_pos).mpr (by nlinarith)
    have h2 : u / v ≤ (2 / δ) ^ 2 := (div_le_iff₀ hv_pos).mpr (by
      calc u ≤ 4 := hu_hi
        _ = (2 / δ) ^ 2 * δ ^ 2 := by field_simp [hδ0.ne']; ring
        _ ≤ (2 / δ) ^ 2 * v := by gcongr)
    rw [abs_le]; constructor
    · have := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, show δ / 2 = (2 / δ)⁻¹ by field_simp [hδ0.ne'], Real.log_inv] at this
      push_cast at this; linarith
    · have := Real.log_le_log (div_pos hu_pos hv_pos) h2
      rw [Real.log_pow] at this; push_cast at this; linarith
  have hhell := sub_mul_log_div_ge_four_sq_sqrt hu_pos hv_pos
  have hsqrt_diff : ∀ s t : ℝ, 0 ≤ s → s ≤ t → Real.sqrt t - Real.sqrt s ≤ Real.sqrt (t - s) :=
    fun s t hs hst ↦ Real.le_sqrt_of_sq_le (by
      nlinarith [Real.sq_sqrt hs, Real.sq_sqrt (le_trans hs hst),
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hst) (Real.sqrt_nonneg s)])
  have hd1 : |Real.sqrt u - Real.sqrt x| ≤ Real.sqrt (3 * δ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith)))]
    exact (hsqrt_diff x u hx0 (by linarith)).trans (Real.sqrt_le_sqrt hux.2)
  have hd2 : |Real.sqrt v - Real.sqrt y| ≤ Real.sqrt (3 * δ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith)))]
    exact (hsqrt_diff y v hy0 (by linarith)).trans (Real.sqrt_le_sqrt hvy.2)
  have htri : |Real.sqrt x - Real.sqrt y| ≤ |Real.sqrt u - Real.sqrt v| + 2 * Real.sqrt (3 * δ) :=
    by
      rw [show Real.sqrt x - Real.sqrt y =
        (Real.sqrt u - Real.sqrt v) - (Real.sqrt u - Real.sqrt x) + (Real.sqrt v - Real.sqrt y)
        by ring]
      calc _ ≤ |Real.sqrt u - Real.sqrt v - (Real.sqrt u - Real.sqrt x)| +
              |Real.sqrt v - Real.sqrt y| := abs_add_le _ _
        _ ≤ |Real.sqrt u - Real.sqrt v| + |Real.sqrt u - Real.sqrt x| +
              |Real.sqrt v - Real.sqrt y| := by gcongr; exact abs_sub _ _
        _ ≤ _ := by linarith
  have hsq_xy : (Real.sqrt x - Real.sqrt y) ^ 2 ≤ 2 * (Real.sqrt u - Real.sqrt v) ^ 2 + 24 * δ :=
    by
      have h2 := pow_le_pow_left₀ (abs_nonneg _) htri 2; rw [sq_abs] at h2
      have hsq3 : Real.sqrt (3 * δ) ^ 2 = 3 * δ := Real.sq_sqrt (by positivity)
      nlinarith [sq_nonneg (|Real.sqrt u - Real.sqrt v| - 2 * Real.sqrt (3 * δ)),
        sq_abs (Real.sqrt u - Real.sqrt v)]
  have herr : |((u - x) - (v - y)) * Real.log (u / v)| ≤ 12 * δ * Real.log (2 / δ) := by
    rw [abs_mul]
    exact (mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩ : |(u - x) - (v - y)| ≤ 6 * δ)
      hlog_uv (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hlin : (x - y) * Real.log (u / v) =
      (u - v) * Real.log (u / v) - ((u - x) - (v - y)) * Real.log (u / v) := by ring
  linarith [(abs_le.mp herr).2]

private lemma edgePotential_drift_upper {d n q : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hS2 : 2 ≤ d * n) {p : RegPairing d n × (Fin n → Fin q)}
    (hp : p ∈ properPairingColoringsFinset d n q) :
    colorSwitchKernelOp d n q (edgePotential δ) p - edgePotential δ p ≤
      -edgeDetResidual (edgeColorFreq p.1 p.2) +
        (q : ℝ) ^ 4 * (48 * δ + 12 * δ * Real.log (2 / δ)) +
        4 / (δ * ((d * n : ℕ) : ℝ)) := by
  have hm := SimpleGraph.mem_pairingFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hprop := (Finset.mem_filter.mp hp).2
  set m := p.1; set σ := p.2; set S : ℝ := ((d * n : ℕ) : ℝ); set Q := edgeColorFreq m σ
  have hSpos : 0 < S := Nat.cast_pos.mpr (by omega)
  have hSm1 : 0 < S - 1 := by
    have : (2 : ℝ) ≤ ((d * n : ℕ) : ℝ) := by exact_mod_cast hS2
    linarith
  have hD_card : (#(distinctHalfEdgePairs d n) : ℝ) = S * (S - 1) := by
    rw [card_distinctHalfEdgePairs]; push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ d * n)]; dsimp only [S]; push_cast; ring
  have hDpos : 0 < (#(distinctHalfEdgePairs d n) : ℝ) := by rw [hD_card]; positivity
  rw [colorSwitchKernelOp, show (#(distinctHalfEdgePairs d n) : ℝ)⁻¹ *
      (∑ qp ∈ distinctHalfEdgePairs d n,
        edgePotential δ (colorSwitchStep m σ qp.1 qp.2, σ)) - edgePotential δ (m, σ) =
      (#(distinctHalfEdgePairs d n) : ℝ)⁻¹ * ∑ qp ∈ distinctHalfEdgePairs d n,
        (edgePotential δ (colorSwitchStep m σ qp.1 qp.2, σ) - edgePotential δ (m, σ)) by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
        inv_mul_cancel_left₀ hDpos.ne']]
  let isDist (a b c e : Fin q) : Prop := a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e
  let logRatio (a b c e : Fin q) : ℝ :=
    Real.log (((Q a e + δ) * (Q c b + δ)) / ((Q a b + δ) * (Q c e + δ)))
  have hpt_le (qp : RegHalfEdge d n × RegHalfEdge d n) :
      edgePotential δ (colorSwitchStep m σ qp.1 qp.2, σ) - edgePotential δ (m, σ) ≤
        (if isDist (σ qp.1.1) (σ (m qp.1).1) (σ qp.2.1) (σ (m qp.2).1) then
          logRatio (σ qp.1.1) (σ (m qp.1).1) (σ qp.2.1) (σ (m qp.2).1) else 0) +
        4 / (δ * S) := by
    by_cases hd : isDist (σ qp.1.1) (σ (m qp.1).1) (σ qp.2.1) (σ (m qp.2).1)
    · rw [ite_eq_left hd, (edgePotential_switch_distinct hm hprop hd (δ := δ)).2]
      set a := σ qp.1.1; set b := σ (m qp.1).1; set c := σ qp.2.1; set e := σ (m qp.2).1
      have hpos_ab : 1 / S ≤ Q a b := by
        dsimp only [Q, edgeColorFreq]; gcongr
        exact_mod_cast (Finset.card_pos.mpr ⟨qp.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, rfl, rfl⟩⟩ : 1 ≤ halfEdgeEdgeCount (fun h ↦ σ h.1) m a b)
      have hpos_ce : 1 / S ≤ Q c e := by
        dsimp only [Q, edgeColorFreq]; gcongr
        exact_mod_cast (Finset.card_pos.mpr ⟨qp.2, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, rfl, rfl⟩⟩ : 1 ≤ halfEdgeEdgeCount (fun h ↦ σ h.1) m c e)
      have hb1 := (xlogx_step_bounds (u := Q a b + δ) (t := -(1 / S))
        (by linarith [(edgeColorFreq_bounds m σ a b).1]) (by linarith)).2
      have hb2 := (xlogx_step_bounds (u := Q c e + δ) (t := -(1 / S))
        (by linarith [(edgeColorFreq_bounds m σ c e).1]) (by linarith)).2
      have hb3 := (xlogx_step_bounds (u := Q a e + δ) (t := 1 / S)
        (by linarith [(edgeColorFreq_bounds m σ a e).1])
        (by linarith [(edgeColorFreq_bounds m σ a e).1, show (0 : ℝ) < 1 / S by positivity])).2
      have hb4 := (xlogx_step_bounds (u := Q c b + δ) (t := 1 / S)
        (by linarith [(edgeColorFreq_bounds m σ c b).1])
        (by linarith [(edgeColorFreq_bounds m σ c b).1, show (0 : ℝ) < 1 / S by positivity])).2
      have hinv (x : ℝ) (hx : 0 ≤ x) : (1 / S) ^ 2 / (x + δ) ≤ 1 / (δ * S ^ 2) := by
        calc (1 / S) ^ 2 / (x + δ) ≤ (1 / S) ^ 2 / δ := by gcongr; linarith
          _ = 1 / (δ * S ^ 2) := by field_simp [hδ0.ne', hSpos.ne']
      have hinv1 := hinv (Q a b) (edgeColorFreq_bounds m σ a b).1
      have hinv2 := hinv (Q c e) (edgeColorFreq_bounds m σ c e).1
      have hinv3 := hinv (Q a e) (edgeColorFreq_bounds m σ a e).1
      have hinv4 := hinv (Q c b) (edgeColorFreq_bounds m σ c b).1
      have hlog : logRatio a b c e = Real.log (Q a e + δ) + Real.log (Q c b + δ) -
          Real.log (Q a b + δ) - Real.log (Q c e + δ) := by
        dsimp only [logRatio]
        have hp1 : 0 < Q a e + δ := by linarith [(edgeColorFreq_bounds m σ a e).1]
        have hp2 : 0 < Q c b + δ := by linarith [(edgeColorFreq_bounds m σ c b).1]
        have hp3 : 0 < Q a b + δ := by linarith [(edgeColorFreq_bounds m σ a b).1]
        have hp4 : 0 < Q c e + δ := by linarith [(edgeColorFreq_bounds m σ c e).1]
        rw [Real.log_div (mul_pos hp1 hp2).ne' (mul_pos hp3 hp4).ne',
          Real.log_mul hp1.ne' hp2.ne', Real.log_mul hp3.ne' hp4.ne']; ring
      have hsum4 : ((Q a b - 1 / S + δ) * Real.log (Q a b - 1 / S + δ) -
            (Q a b + δ) * Real.log (Q a b + δ)) +
          ((Q c e - 1 / S + δ) * Real.log (Q c e - 1 / S + δ) -
            (Q c e + δ) * Real.log (Q c e + δ)) +
          ((Q a e + 1 / S + δ) * Real.log (Q a e + 1 / S + δ) -
            (Q a e + δ) * Real.log (Q a e + δ)) +
          ((Q c b + 1 / S + δ) * Real.log (Q c b + 1 / S + δ) -
            (Q c b + δ) * Real.log (Q c b + δ)) ≤
          (1 / S) * logRatio a b c e + 4 * (1 / (δ * S ^ 2)) := by
        rw [hlog]; simp only [show ∀ x : ℝ, x - 1 / S + δ = x + δ + -(1 / S) by intro; ring,
          show ∀ x : ℝ, x + 1 / S + δ = x + δ + 1 / S by intro; ring, neg_sq] at hb1 hb2 hb3 hb4 ⊢
        linarith
      calc S * _ ≤ S * ((1 / S) * logRatio a b c e + 4 * (1 / (δ * S ^ 2))) := by gcongr
        _ = logRatio a b c e + 4 / (δ * S) := by field_simp [hSpos.ne', hδ0.ne']
    · rw [ite_eq_right hd, zero_add]
      have heq := halfEdgeEdgeCount_colorSwitchStep_unchanged hm hprop hd
      have hpot : edgePotential δ (colorSwitchStep m σ qp.1 qp.2, σ) = edgePotential δ (m, σ) := by
        simp only [edgePotential, edgeColorFreq, heq]
      rw [hpot, sub_self]; positivity
  have hsum_step : (#(distinctHalfEdgePairs d n) : ℝ)⁻¹ * ∑ qp ∈ distinctHalfEdgePairs d n,
        (edgePotential δ (colorSwitchStep m σ qp.1 qp.2, σ) - edgePotential δ (m, σ)) ≤
      (S / (S - 1)) * (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ e : Fin q,
        if isDist a b c e then Q a b * Q c e * logRatio a b c e else 0) + 4 / (δ * S) := by
    have h1 := Finset.sum_le_sum fun qp (_ : qp ∈ distinctHalfEdgePairs d n) ↦ hpt_le qp
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    have hfib : ∑ qp ∈ distinctHalfEdgePairs d n,
          (if isDist (σ qp.1.1) (σ (m qp.1).1) (σ qp.2.1) (σ (m qp.2).1) then
            logRatio (σ qp.1.1) (σ (m qp.1).1) (σ qp.2.1) (σ (m qp.2).1) else 0) =
        S ^ 2 * ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ e : Fin q,
          if isDist a b c e then Q a b * Q c e * logRatio a b c e else 0 := by
      let g (qp : RegHalfEdge d n × RegHalfEdge d n) : (Fin q × Fin q) × (Fin q × Fin q) :=
        ((σ qp.1.1, σ (m qp.1).1), (σ qp.2.1, σ (m qp.2).1))
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := g)
        (fun _ _ ↦ Finset.mem_univ _), Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_congr rfl fun qp hqp ↦ by
        have h := (Finset.mem_filter.mp hqp).2
        have h1 := Prod.mk.inj (Prod.mk.inj h).1; have h2 := Prod.mk.inj (Prod.mk.inj h).2
        dsimp only [g] at h1 h2; rw [h1.1, h1.2, h2.1, h2.2],
        Finset.sum_const, nsmul_eq_mul]
      by_cases hd : isDist a b c e
      · rw [ite_eq_left hd, ite_eq_left hd]
        have hcard : #((distinctHalfEdgePairs d n).filter fun qp ↦ g qp = ((a, b), (c, e))) =
            halfEdgeEdgeCount (fun h ↦ σ h.1) m a b * halfEdgeEdgeCount (fun h ↦ σ h.1) m c e := by
          rw [show (distinctHalfEdgePairs d n).filter (fun qp ↦ g qp = ((a, b), (c, e))) =
              (Finset.univ.filter fun i : RegHalfEdge d n ↦ σ i.1 = a ∧ σ (m i).1 = b) ×ˢ
              (Finset.univ.filter fun j : RegHalfEdge d n ↦ σ j.1 = c ∧ σ (m j).1 = e) by
            ext ⟨i, j⟩
            simp only [distinctHalfEdgePairs, g, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_product, Prod.mk.injEq]
            exact ⟨fun ⟨_, ⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩,
              fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨fun heq ↦ hd.2.1 (by rw [← h1, heq, h3]),
                ⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩, Finset.card_product]; rfl
        rw [hcard]; dsimp only [Q, edgeColorFreq, S]; push_cast
        have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h ↦ by simp [h] at hS2)
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h ↦ by simp [h] at hS2)
        field_simp [hd0, hn0]
      · simp [hd]
    calc (#(distinctHalfEdgePairs d n) : ℝ)⁻¹ * _
        ≤ (#(distinctHalfEdgePairs d n) : ℝ)⁻¹ *
            ((∑ qp ∈ distinctHalfEdgePairs d n,
              if isDist (σ qp.1.1) (σ (m qp.1).1) (σ qp.2.1) (σ (m qp.2).1) then
                logRatio (σ qp.1.1) (σ (m qp.1).1) (σ qp.2.1) (σ (m qp.2).1) else 0) +
              (#(distinctHalfEdgePairs d n) : ℝ) * (4 / (δ * S))) := by gcongr
      _ = (S / (S - 1)) * (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ e : Fin q,
            if isDist a b c e then Q a b * Q c e * logRatio a b c e else 0) + 4 / (δ * S) := by
          rw [hfib, mul_add, inv_mul_cancel_left₀ hDpos.ne', hD_card]
          field_simp [hSpos.ne', hSm1.ne']
  have hpair : (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ e : Fin q,
        if isDist a b c e then Q a b * Q c e * logRatio a b c e else 0) =
      -(1 / 2 : ℝ) * ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ e : Fin q,
        if isDist a b c e then (Q a b * Q c e - Q a e * Q c b) *
          Real.log (((Q a b + δ) * (Q c e + δ)) / ((Q a e + δ) * (Q c b + δ))) else 0 := by
    let F (a b c e : Fin q) : ℝ := if isDist a b c e then Q a b * Q c e * logRatio a b c e else 0
    have hsw : (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ e : Fin q, F a b c e) =
        ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ e : Fin q, F a e c b := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
    have hadd : (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ e : Fin q, F a b c e) +
        (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ e : Fin q, F a e c b) =
        -(∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ e : Fin q,
          if isDist a b c e then (Q a b * Q c e - Q a e * Q c b) *
            Real.log (((Q a b + δ) * (Q c e + δ)) / ((Q a e + δ) * (Q c b + δ))) else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ by
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ by
          rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun c _ ↦ by
            rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            have hiff : isDist a e c b ↔ isDist a b c e := by dsimp only [isDist]; tauto
            by_cases hd : isDist a b c e
            · have hp1 : 0 < (Q a e + δ) * (Q c b + δ) := mul_pos
                (by linarith [(edgeColorFreq_bounds m σ a e).1])
                (by linarith [(edgeColorFreq_bounds m σ c b).1])
              have hp2 : 0 < (Q a b + δ) * (Q c e + δ) := mul_pos
                (by linarith [(edgeColorFreq_bounds m σ a b).1])
                (by linarith [(edgeColorFreq_bounds m σ c e).1])
              simp only [F, hd, hiff.mpr hd, ↓reduceIte, logRatio]
              rw [Real.log_div hp1.ne' hp2.ne', Real.log_div hp2.ne' hp1.ne']; ring
            · simp [F, hd, mt hiff.mp hd]
    linarith
  have hterm_ge (a b c e : Fin q) :
      (1 / 2 : ℝ) * ((Q a b * Q c e - Q a e * Q c b) *
        Real.log (((Q a b + δ) * (Q c e + δ)) / ((Q a e + δ) * (Q c b + δ)))) ≥
      (Real.sqrt (Q a b * Q c e) - Real.sqrt (Q a e * Q c b)) ^ 2 -
        (24 * δ + 6 * δ * Real.log (2 / δ)) :=
    shifted_log_hellinger_lower hδ0 hδ1 (edgeColorFreq_bounds m σ a b)
      (edgeColorFreq_bounds m σ c e) (edgeColorFreq_bounds m σ a e) (edgeColorFreq_bounds m σ c b)
  have hlog2_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hsum_neg : (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ e : Fin q,
        if isDist a b c e then Q a b * Q c e * logRatio a b c e else 0) ≤
      -edgeDetResidual Q + (q : ℝ) ^ 4 * (24 * δ + 6 * δ * Real.log (2 / δ)) := by
    rw [hpair]
    have hconst : (q : ℝ) ^ 4 * (24 * δ + 6 * δ * Real.log (2 / δ)) =
        ∑ _a : Fin q, ∑ _b : Fin q, ∑ _c : Fin q, ∑ _e : Fin q,
          (24 * δ + 6 * δ * Real.log (2 / δ)) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hge : edgeDetResidual Q ≤ (1 / 2 : ℝ) * (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q,
          ∑ e : Fin q, if isDist a b c e then (Q a b * Q c e - Q a e * Q c b) *
            Real.log (((Q a b + δ) * (Q c e + δ)) / ((Q a e + δ) * (Q c b + δ))) else 0) +
        (q : ℝ) ^ 4 * (24 * δ + 6 * δ * Real.log (2 / δ)) := by
      rw [edgeDetResidual, hconst, Finset.mul_sum]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
        Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun e _ ↦ ?_
      by_cases hd : isDist a b c e
      · dsimp only [isDist] at hd ⊢; rw [ite_eq_left hd, ite_eq_left hd]
        linarith [hterm_ge a b c e]
      · dsimp only [isDist] at hd ⊢; rw [ite_eq_right hd, ite_eq_right hd, mul_zero, zero_add]
        positivity
    linarith
  have hratio_ge : 1 ≤ S / (S - 1) := (one_le_div hSm1).mpr (by linarith)
  have hratio_le : S / (S - 1) ≤ 2 := (div_le_iff₀ hSm1).mpr
    (by linarith [show (2 : ℝ) ≤ ((d * n : ℕ) : ℝ) by exact_mod_cast hS2])
  have hRnn : 0 ≤ edgeDetResidual Q :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hCnn : 0 ≤ (q : ℝ) ^ 4 * (24 * δ + 6 * δ * Real.log (2 / δ)) := by positivity
  calc _ ≤ (S / (S - 1)) * (-edgeDetResidual Q +
            (q : ℝ) ^ 4 * (24 * δ + 6 * δ * Real.log (2 / δ))) + 4 / (δ * S) :=
        hsum_step.trans (add_le_add (mul_le_mul_of_nonneg_left hsum_neg (by positivity)) le_rfl)
    _ ≤ -edgeDetResidual Q + (q : ℝ) ^ 4 * (48 * δ + 12 * δ * Real.log (2 / δ)) + 4 / (δ * S) := by
        nlinarith

/-- **Step 2 of Lemma B.2**: `𝔼_{ℙ_col}[R(Q)] → 0` along `admissibleFilter d`. -/
theorem edgeDetResidual_tendsto_zero {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hcol : IsColorableWHP d q) (hrs : IsReplicaSymmetric (pottsKernel d q) d 0) :
    Tendsto (fun n ↦ ∫ p, edgeDetResidual (edgeColorFreq p.1 p.2) ∂quenchedColoringMeasure d n q)
      (admissibleFilter d) (𝓝 0) := by
  have hdir := plantedDirichletForm_tendsto_zero hd hq hcol hrs
  obtain ⟨cstar, hcstar, hcp⟩ := exists_simpleColorableProb_lower hd (by omega) hcol
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq4_pos : (0 : ℝ) < (q : ℝ) ^ 4 := by positivity
  set c : ℝ := min 1 (ε / (300 * (q : ℝ) ^ 4))
  have hc_pos : 0 < c := lt_min zero_lt_one (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc_ub : c ≤ ε / (300 * (q : ℝ) ^ 4) := min_le_right _ _
  set δ : ℝ := c ^ 2
  have hδ0 : 0 < δ := sq_pos_of_pos hc_pos
  have hδ1 : δ ≤ 1 := by dsimp only [δ]; nlinarith
  have hsqrt_δ : Real.sqrt δ = c := Real.sqrt_sq hc_pos.le
  have hlog_bd : δ * Real.log (2 / δ) ≤ 3 * c := by
    set t := Real.sqrt (2 / δ)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have hlogt : Real.log (2 / δ) ≤ 2 * t := by
      rw [show (2 : ℝ) / δ = t ^ 2 by exact (Real.sq_sqrt (by positivity)).symm, Real.log_pow]
      push_cast; linarith [Real.log_le_sub_one_of_pos ht]
    have ht_le : 2 * t ≤ 3 / c := by
      have ht_eq : t = Real.sqrt 2 / c := by
        dsimp only [t]; rw [Real.sqrt_div (by norm_num), hsqrt_δ]
      have hs2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      rw [ht_eq, show 2 * (Real.sqrt 2 / c) = (2 * Real.sqrt 2) / c by ring]
      exact div_le_div_of_nonneg_right (by linarith) hc_pos.le
    calc δ * Real.log (2 / δ) ≤ δ * (3 / c) :=
          mul_le_mul_of_nonneg_left (hlogt.trans ht_le) hδ0.le
      _ = 3 * c := by dsimp only [δ]; field_simp [hc_pos.ne']
  have hδ_small : (q : ℝ) ^ 4 * (48 * δ + 12 * δ * Real.log (2 / δ)) < ε / 3 := by
    have hδ_le_c : δ ≤ c := by dsimp only [δ]; nlinarith
    calc (q : ℝ) ^ 4 * (48 * δ + 12 * δ * Real.log (2 / δ))
        ≤ (q : ℝ) ^ 4 * (84 * c) := by nlinarith
      _ ≤ (q : ℝ) ^ 4 * (84 * (ε / (300 * (q : ℝ) ^ 4))) := by gcongr
      _ = (84 / 300 : ℝ) * ε := by field_simp [hq4_pos.ne']
      _ < ε / 3 := by linarith
  let L : ℝ := 4 * (Real.log (2 / δ) + 1 + 1 / δ)
  have hL : 0 ≤ L := by
    have : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
    positivity
  have hE_small : ∀ᶠ n in admissibleFilter d,
      2 * L * Real.sqrt (2 * plantedDirichletForm d n q
        (fun p ↦ Real.sqrt (coloringLikelihoodRatio d n q p))) < ε / 3 := by
    have ht : Tendsto (fun n ↦ 2 * L * Real.sqrt (2 * plantedDirichletForm d n q
        (fun p ↦ Real.sqrt (coloringLikelihoodRatio d n q p)))) (admissibleFilter d) (𝓝 0) := by
      simpa using ((hdir.const_mul 2).sqrt).const_mul (2 * L)
    exact ht.eventually (Iio_mem_nhds (by linarith))
  have hS_small : ∀ᶠ n in admissibleFilter d, 4 / (δ * ((d * n : ℕ) : ℝ)) < ε / 3 := by
    have ht : Tendsto (fun n : ℕ ↦ 4 / (δ * ((d * n : ℕ) : ℝ))) (admissibleFilter d) (𝓝 0) :=
      (tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop.comp
        ((Filter.tendsto_atTop_atTop).mpr fun b ↦ ⟨b, fun n hn ↦ by nlinarith⟩)).const_mul_atTop
        hδ0)).mono_left inf_le_left
    exact ht.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [hcp, hE_small, hS_small,
    Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 2)] with n hcn hEb hSb hn2
  have hne : (simpleColorablePairingsFinset d n q).Nonempty := Finset.card_pos.mp (by
    have hpos : 0 < (#(simpleColorablePairingsFinset d n q) : ℝ) /
        (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ) :=
      lt_of_lt_of_le hcstar (simpleColorableProb_eq_div d n q ▸ hcn)
    by_contra h0; push Not at h0; simp [Nat.eq_zero_of_le_zero h0] at hpos)
  have hRnn : 0 ≤ ∫ p, edgeDetResidual (edgeColorFreq p.1 p.2) ∂quenchedColoringMeasure d n q := by
    rw [integral_quenchedColoringMeasure]
    exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (quenchedColoringPMF_nonneg d n q p)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  have hibp := hard_coloring_ibp hne (by nlinarith : 2 ≤ d * n) (edgePotential δ) hL
    (fun p hp qp _ ↦ edgePotential_lip hδ0 hδ1 (by nlinarith) hp)
  have hdrift : ∫ p, (colorSwitchKernelOp d n q (edgePotential δ) p - edgePotential δ p)
        ∂quenchedColoringMeasure d n q ≤
      -(∫ p, edgeDetResidual (edgeColorFreq p.1 p.2) ∂quenchedColoringMeasure d n q) +
        (q : ℝ) ^ 4 * (48 * δ + 12 * δ * Real.log (2 / δ)) + 4 / (δ * ((d * n : ℕ) : ℝ)) := by
    simp_rw [integral_quenchedColoringMeasure]
    have hsum1 : ∑ p, quenchedColoringPMF d n q p *
          (colorSwitchKernelOp d n q (edgePotential δ) p - edgePotential δ p) ≤
        ∑ p, quenchedColoringPMF d n q p *
          (-edgeDetResidual (edgeColorFreq p.1 p.2) +
            (q : ℝ) ^ 4 * (48 * δ + 12 * δ * Real.log (2 / δ)) + 4 / (δ * ((d * n : ℕ) : ℝ))) := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      by_cases hp : p.1 ∈ simpleColorablePairingsFinset d n q ∧ IsProperPairingColoring p.1 p.2
      · have hp_mem : p ∈ properPairingColoringsFinset d n q := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp.1).1).1,
            Finset.mem_univ _⟩, hp.2⟩
        exact mul_le_mul_of_nonneg_left (edgePotential_drift_upper hδ0 hδ1 (by nlinarith) hp_mem)
          (quenchedColoringPMF_nonneg d n q p)
      · simp [quenchedColoringPMF, hp]
    refine hsum1.trans_eq ?_
    simp_rw [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
      sum_quenchedColoringPMF hne, one_mul]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hRnn]
  linarith [(abs_le.mp hibp).1]

end SwitchPotential

/-! ### 3. Algebraic Matrix Rigidity and Lemma B.2 (`lem:hard-coloring-edge-type`) -/

section EdgeTypeConcentration

/-- Algebraic rigidity for Lemma B.2: any symmetric nonnegative zero-diagonal matrix `Q` on `Fin q`
(`q ≥ 3`) with constant row sums `1/q` and `edgeDetResidual Q = 0` is uniform off-diagonal. -/
theorem edge_matrix_rigidity {q : ℕ} (hq : 3 ≤ q) {Q : Fin q → Fin q → ℝ}
    (hnn : ∀ a b, 0 ≤ Q a b) (hsymm : ∀ a b, Q a b = Q b a) (hdiag : ∀ a, Q a a = 0)
    (hrow : ∀ a, ∑ b : Fin q, Q a b = 1 / (q : ℝ)) (hdet : edgeDetResidual Q = 0) :
    ∀ a b : Fin q, a ≠ b → Q a b = 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hcross : ∀ a b c e : Fin q, a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e →
      Q a b * Q c e = Q a e * Q c b := fun a b c e hab hac hae hbc hbe hce ↦ by
    have hzero : (Real.sqrt (Q a b * Q c e) - Real.sqrt (Q a e * Q c b)) ^ 2 = 0 := by
      have hterm_nn : ∀ r : Fin q, ∀ s : Fin q, ∀ t : Fin q, ∀ u : Fin q,
          0 ≤ (if r ≠ s ∧ r ≠ t ∧ r ≠ u ∧ s ≠ t ∧ s ≠ u ∧ t ≠ u then
            (Real.sqrt (Q r s * Q t u) - Real.sqrt (Q r u * Q t s)) ^ 2 else 0) :=
        fun _ _ _ _ ↦ by split_ifs <;> positivity
      have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
        Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun u _ ↦
          hterm_nn r s t u).mp hdet a (Finset.mem_univ a)
      have hb0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
        Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun u _ ↦ hterm_nn a s t u).mp ha0 b
        (Finset.mem_univ b)
      have hc0 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
        Finset.sum_nonneg fun u _ ↦ hterm_nn a b t u).mp hb0 c (Finset.mem_univ c)
      have he0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ hterm_nn a b c u).mp hc0 e
        (Finset.mem_univ e)
      simpa [hab, hac, hae, hbc, hbe, hce] using he0
    have hsq := sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
    have h1 := congrArg (· ^ 2) hsq
    rwa [Real.sq_sqrt (mul_nonneg (hnn a b) (hnn c e)),
      Real.sq_sqrt (mul_nonneg (hnn a e) (hnn c b))] at h1
  by_cases hq3 : q = 3
  · subst hq3; intro a b hab
    have ⟨c, hca, hcb⟩ : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by fin_cases a <;> fin_cases b <;> decide
    have hsum3 (x y z : Fin 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
        Q x y + Q x z = 1 / (3 : ℝ) := by
      have huniv : (Finset.univ : Finset (Fin 3)) = {x, y, z} :=
        (Finset.eq_univ_of_card ({x, y, z} : Finset (Fin 3)) (by
          rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
            Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton,
            Fintype.card_fin])).symm
      have := hrow x
      rw [huniv, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
        Finset.sum_singleton, hdiag x, zero_add] at this
      simpa using this
    have h1 := hsum3 a b c hab hca.symm hcb.symm
    have h2 := hsum3 b a c hab.symm hcb.symm hca.symm
    have h3 := hsum3 c a b hca hcb hab
    rw [hsymm b a] at h2; rw [hsymm c a, hsymm c b] at h3; norm_num; linarith
  · have hq4 : 4 ≤ q := by omega
    have hne_pairs : (Finset.univ : Finset (Fin q × Fin q)).Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
    obtain ⟨⟨a₀, b₀⟩, _, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun p : Fin q × Fin q ↦ Q p.1 p.2) hne_pairs
    set mstar := Q a₀ b₀
    have hm_pos : 0 < mstar := by
      have htot : ∑ p : Fin q × Fin q, Q p.1 p.2 = 1 := by
        rw [Fintype.sum_prod_type]; simp_rw [hrow, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp [hq_pos.ne']
      have hle : (1 : ℝ) ≤ ((q : ℝ) ^ 2) * mstar := by
        calc (1 : ℝ) = ∑ p : Fin q × Fin q, Q p.1 p.2 := htot.symm
          _ ≤ ∑ _p : Fin q × Fin q, mstar := Finset.sum_le_sum fun p _ ↦ hmax p (Finset.mem_univ p)
          _ = ((q : ℝ) ^ 2) * mstar := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                nsmul_eq_mul]; push_cast; ring
      nlinarith
    have ha0b0 : a₀ ≠ b₀ := fun h ↦ by subst h; linarith [hdiag a₀]
    have hpos_adj : ∀ u v c : Fin q, u ≠ v → Q u v = mstar → c ≠ u → c ≠ v → 0 < Q u c := by
      intro u v c huv huv_eq hcu hcv
      by_contra h0
      have hQuc : Q u c = 0 := le_antisymm (not_lt.mp h0) (hnn u c)
      have hQce : ∀ e : Fin q, e ≠ u → e ≠ v → e ≠ c → Q c e = 0 := fun e heu hev hec ↦ by
        have hcr := hcross u v e c huv heu.symm hcu.symm hev.symm hcv.symm hec
        rw [huv_eq, hQuc, zero_mul, hsymm e c] at hcr
        exact (mul_eq_zero.mp hcr).resolve_left hm_pos.ne'
      have hQvc : Q c v = 1 / (q : ℝ) := by
        have hrc := hrow c
        have hsub : ∑ e : Fin q, Q c e = Q c v := by
          rw [Finset.sum_eq_single v]
          · intro e _ hev
            by_cases heu : e = u; · rw [heu, hsymm c u, hQuc]
            by_cases hec : e = c; · rw [hec, hdiag c]
            exact hQce e heu hev hec
          · intro hv; exact False.elim (hv (Finset.mem_univ v))
        linarith
      have hrv := hrow v
      have hge : Q v u + Q v c ≤ ∑ e : Fin q, Q v e := by
        rw [← Finset.sum_pair hcu.symm]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ hnn v _
      rw [hsymm v u, huv_eq, hsymm v c, hQvc, hrv] at hge; linarith
    have hQa0_pos : ∀ c : Fin q, c ≠ a₀ → c ≠ b₀ → 0 < Q a₀ c :=
      fun c h1 h2 ↦ hpos_adj a₀ b₀ c ha0b0 rfl h1 h2
    have hQb0_pos : ∀ c : Fin q, c ≠ a₀ → c ≠ b₀ → 0 < Q b₀ c :=
      fun c h1 h2 ↦ hpos_adj b₀ a₀ c ha0b0.symm (hsymm b₀ a₀) h2 h1
    let rest : Finset (Fin q) := Finset.univ.filter fun c ↦ c ≠ a₀ ∧ c ≠ b₀
    have hrest_card : #rest = q - 2 := by
      have : rest = (Finset.univ \ {a₀, b₀}) := by ext c; simp [rest]
      rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_pair ha0b0]
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < #rest)
    have hc₀_ne := (Finset.mem_filter.mp hc₀).2
    let lam : ℝ := Q a₀ c₀ / Q b₀ c₀
    have hratio : ∀ c ∈ rest, Q a₀ c = lam * Q b₀ c := fun c hc ↦ by
      have hne := (Finset.mem_filter.mp hc).2
      have hb_pos := hQb0_pos c hne.1 hne.2
      have hb0_pos := hQb0_pos c₀ hc₀_ne.1 hc₀_ne.2
      by_cases hcc0 : c = c₀
      · subst hcc0; dsimp only [lam]; field_simp [hb0_pos.ne']
      · have hcr := hcross a₀ c b₀ c₀ hne.1.symm ha0b0 hc₀_ne.1.symm hne.2 hcc0 hc₀_ne.2.symm
        rw [hsymm b₀ c] at hcr
        have : Q a₀ c * Q b₀ c₀ = Q a₀ c₀ * Q b₀ c := by rw [hsymm c b₀] at hcr; exact hcr
        dsimp only [lam]; field_simp [hb0_pos.ne']; linarith
    have hsum_rest_a₀ : ∑ c ∈ rest, Q a₀ c = 1 / (q : ℝ) - mstar := by
      have hpart : (Finset.univ : Finset (Fin q)) = insert a₀ (insert b₀ rest) := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, rest, Finset.mem_filter, true_and,
          true_iff]; tauto
      have h1 := hrow a₀
      rw [hpart, Finset.sum_insert (by simp [rest, ha0b0]), Finset.sum_insert (by simp [rest]),
        hdiag a₀, zero_add] at h1
      linarith
    have hsum_rest_b₀ : ∑ c ∈ rest, Q b₀ c = 1 / (q : ℝ) - mstar := by
      have hpart : (Finset.univ : Finset (Fin q)) = insert b₀ (insert a₀ rest) := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, rest, Finset.mem_filter, true_and,
          true_iff]; tauto
      have h1 := hrow b₀
      rw [hpart, Finset.sum_insert (by simp [rest, ha0b0.symm]), Finset.sum_insert (by simp [rest]),
        hdiag b₀, zero_add, hsymm b₀ a₀] at h1
      linarith
    have hrest_pos : 0 < 1 / (q : ℝ) - mstar := by
      rw [← hsum_rest_a₀]
      exact lt_of_lt_of_le (hQa0_pos c₀ hc₀_ne.1 hc₀_ne.2)
        (Finset.single_le_sum (fun c _ ↦ hnn a₀ c) hc₀)
    have hlam : lam = 1 := by
      have hmul : ∑ c ∈ rest, Q a₀ c = lam * ∑ c ∈ rest, Q b₀ c := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl hratio
      rw [hsum_rest_a₀, hsum_rest_b₀] at hmul; nlinarith
    have hbc_eq : ∀ c ∈ rest, Q a₀ c = Q b₀ c := fun c hc ↦ by simpa [hlam] using hratio c hc
    have hQce_eq : ∀ c ∈ rest, ∀ e ∈ rest, c ≠ e → Q c e = Q a₀ c * Q a₀ e / mstar :=
      fun c hc e he hce ↦ by
        have hnc := (Finset.mem_filter.mp hc).2; have hne := (Finset.mem_filter.mp he).2
        have hcr := hcross a₀ b₀ c e ha0b0 hnc.1.symm hne.1.symm hnc.2.symm hne.2.symm hce
        rw [hsymm c b₀, ← hbc_eq c hc] at hcr; field_simp [hm_pos.ne']; linarith
    set B : ℝ := 1 / (q : ℝ) - mstar
    have hrow_c : ∀ c ∈ rest, Q a₀ c * (2 + (B - Q a₀ c) / mstar) = 1 / (q : ℝ) := fun c hc ↦ by
      have hnc := (Finset.mem_filter.mp hc).2
      have hpart : (Finset.univ : Finset (Fin q)) = insert a₀ (insert b₀ rest) := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, rest, Finset.mem_filter, true_and,
          true_iff]; tauto
      have h1 := hrow c
      rw [hpart, Finset.sum_insert (by simp [rest, ha0b0]), Finset.sum_insert (by simp [rest]),
        hsymm c a₀, hsymm c b₀, ← hbc_eq c hc] at h1
      have hsum_ce : ∑ e ∈ rest, Q c e = Q a₀ c * (B - Q a₀ c) / mstar := by
        have h1' : ∑ e ∈ rest, Q c e = ∑ e ∈ rest.erase c, Q c e := by
          rw [← Finset.add_sum_erase _ _ hc, hdiag c, zero_add]
        have h2' : ∑ e ∈ rest.erase c, Q a₀ e = B - Q a₀ c := by
          have := Finset.add_sum_erase rest (fun e ↦ Q a₀ e) hc
          linarith [hsum_rest_a₀]
        rw [h1', Finset.sum_congr rfl fun e he ↦ hQce_eq c hc e (Finset.mem_of_mem_erase he)
          (Ne.symm (Finset.ne_of_mem_erase he))]
        simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div, h2']
      rw [hsum_ce] at h1; rw [← h1]; ring
    have hall_b : ∀ c ∈ rest, Q a₀ c = Q a₀ c₀ := fun c hc ↦ by
      have h1 := hrow_c c hc; have h2 := hrow_c c₀ hc₀
      have hle1 : Q a₀ c ≤ mstar := hmax (a₀, c) (Finset.mem_univ _)
      have hle2 : Q a₀ c₀ ≤ mstar := hmax (a₀, c₀) (Finset.mem_univ _)
      have hsub : (Q a₀ c - Q a₀ c₀) * (2 * mstar - Q a₀ c - Q a₀ c₀ + B) = 0 := by
        have hm1 : Q a₀ c * (2 * mstar + B - Q a₀ c) = mstar / (q : ℝ) := by
          field_simp [hm_pos.ne'] at h1 ⊢; linarith
        have hm2 : Q a₀ c₀ * (2 * mstar + B - Q a₀ c₀) = mstar / (q : ℝ) := by
          field_simp [hm_pos.ne'] at h2 ⊢; linarith
        nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (by linarith))
    set bstar : ℝ := Q a₀ c₀
    have hb_pos : 0 < bstar := hQa0_pos c₀ hc₀_ne.1 hc₀_ne.2
    have hB_eq : B = ((q : ℝ) - 2) * bstar := by
      have h1 : ∑ c ∈ rest, Q a₀ c = (#rest : ℝ) * bstar := by
        rw [Finset.sum_congr rfl hall_b, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_rest_a₀, hrest_card, Nat.cast_sub (by omega : 2 ≤ q)] at h1; push_cast at h1
      linarith
    have hmb : mstar = bstar := by
      have h1 := hrow_c c₀ hc₀
      have h2 : mstar + B = 1 / (q : ℝ) := by dsimp only [B]; ring
      have h3 : (mstar - bstar) * (mstar + ((q : ℝ) - 3) * bstar) = 0 := by
        have hq' : bstar * (2 * mstar + B - bstar) = mstar * (mstar + B) := by
          rw [h2]; field_simp [hm_pos.ne'] at h1 ⊢; linarith
        rw [hB_eq] at hq'; nlinarith
      have hpos3 : 0 < mstar + ((q : ℝ) - 3) * bstar := by
        have : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
        nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hpos3.ne')
    have hb_val : bstar = 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
      have : 1 / (q : ℝ) = ((q : ℝ) - 1) * bstar := by linarith [hB_eq, hmb]
      field_simp [hq_pos.ne', hq1_pos.ne'] at this ⊢; linarith
    intro a b hab
    have hmem (x : Fin q) : x = a₀ ∨ x = b₀ ∨ x ∈ rest := by
      by_cases h1 : x = a₀; · left; exact h1
      by_cases h2 : x = b₀; · right; left; exact h2
      right; right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
    rcases hmem a with ha | ha | ha <;> rcases hmem b with hb | hb | hb
    · exact False.elim (hab (ha.trans hb.symm))
    · rw [ha, hb]; exact hmb.trans hb_val
    · rw [ha, hall_b b hb, hb_val]
    · rw [ha, hb, hsymm b₀ a₀]; exact hmb.trans hb_val
    · exact False.elim (hab (ha.trans hb.symm))
    · rw [ha, ← hbc_eq b hb, hall_b b hb, hb_val]
    · rw [hb, hsymm a a₀, hall_b a ha, hb_val]
    · rw [hb, hsymm a b₀, ← hbc_eq a ha, hall_b a ha, hb_val]
    · rw [hQce_eq a ha b hb hab, hall_b a ha, hall_b b hb, hmb,
        show bstar * bstar / bstar = bstar by field_simp [hb_pos.ne'], hb_val]

/-- **Lemma B.2 (`lem:hard-coloring-edge-type`, 100% unconditional)**: under high-probability
`q`-colorability and geometric replica symmetry (`d, q ≥ 3`), the empirical vertex and edge color
frequencies `(n_a/n, E_{ab}/(dn))` under `ℙ_col` converge in probability to `(U_q, P_0)`. -/
theorem hard_coloring_edge_type {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hcol : IsColorableWHP d q) (hrs : IsReplicaSymmetric (pottsKernel d q) d 0) :
    ∀ ε > 0, Tendsto (fun n ↦ (quenchedColoringMeasure d n q).real
        {p : RegPairing d n × (Fin n → Fin q) |
          (∃ a : Fin q, |(vertexSpinCount p.2 a : ℝ) / (n : ℝ) - 1 / (q : ℝ)| ≥ ε) ∨
          (∃ a b : Fin q, a ≠ b ∧
            |edgeColorFreq p.1 p.2 a b - 1 / ((q : ℝ) * ((q : ℝ) - 1))| ≥ ε)})
      (admissibleFilter d) (𝓝 0) := by
  intro ε hε
  let M_space := Fin q → Fin q → ℝ
  let K : Set M_space := {Q | (∀ a b, 0 ≤ Q a b ∧ Q a b ≤ 1) ∧
    (∀ a b, Q a b = Q b a) ∧ (∀ a, Q a a = 0)}
  let Aε : Set M_space := K ∩ {Q | (∃ a : Fin q, |∑ b : Fin q, Q a b - 1 / (q : ℝ)| ≥ ε) ∨
    (∃ a b : Fin q, a ≠ b ∧ |Q a b - 1 / ((q : ℝ) * ((q : ℝ) - 1))| ≥ ε)}
  let F (Q : M_space) : ℝ :=
    (∑ a : Fin q, (∑ b : Fin q, Q a b - 1 / (q : ℝ)) ^ 2) + edgeDetResidual Q
  have hF_nn (Q : M_space) : 0 ≤ F Q := add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  have hcoord (a b : Fin q) : Continuous (fun Q : M_space ↦ Q a b) :=
    (continuous_apply b).comp (continuous_apply a)
  have hF_cont : Continuous F := by
    dsimp only [F, edgeDetResidual]
    refine Continuous.add (continuous_finsetSum _ fun a _ ↦
      ((continuous_finsetSum _ fun b _ ↦ hcoord a b).sub continuous_const).pow 2) ?_
    refine continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
      continuous_finsetSum _ fun c _ ↦ continuous_finsetSum _ fun e _ ↦ ?_
    by_cases h : a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e
    · simp_rw [ite_eq_left h]
      exact (((hcoord a b).mul (hcoord c e)).sqrt.sub
        ((hcoord a e).mul (hcoord c b)).sqrt).pow 2
    · simp_rw [ite_eq_right h]; exact continuous_const
  have hF_pos_on : ∀ Q ∈ Aε, 0 < F Q := fun Q hQ ↦ by
    rcases lt_or_eq_of_le (hF_nn Q) with hpos | h0
    · exact hpos
    · exfalso
      have hsum0 : (∑ a : Fin q, (∑ b : Fin q, Q a b - 1 / (q : ℝ)) ^ 2) = 0 ∧
          edgeDetResidual Q = 0 := by
        have h1 : 0 ≤ ∑ a : Fin q, (∑ b : Fin q, Q a b - 1 / (q : ℝ)) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have h2 : 0 ≤ edgeDetResidual Q :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
        dsimp only [F] at h0; constructor <;> linarith
      have hrow : ∀ a : Fin q, ∑ b : Fin q, Q a b = 1 / (q : ℝ) := fun a ↦ by
        have ha := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0.1 a
          (Finset.mem_univ a)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp ha)
      have hunif := edge_matrix_rigidity hq (fun a b ↦ (hQ.1.1 a b).1) hQ.1.2.1 hQ.1.2.2 hrow
        hsum0.2
      rcases hQ.2 with ⟨a, ha⟩ | ⟨a, b, hab, hab'⟩
      · rw [hrow a, sub_self, abs_zero] at ha; linarith
      · rw [hunif a b hab, sub_self, abs_zero] at hab'; linarith
  have hAε_compact : IsCompact Aε := by
    have hbox : IsCompact {Q : M_space | ∀ a b, Q a b ∈ Set.Icc (0 : ℝ) 1} := by
      have : {Q : M_space | ∀ a b, Q a b ∈ Set.Icc (0 : ℝ) 1} =
          Set.pi Set.univ fun _ : Fin q ↦ Set.pi Set.univ fun _ : Fin q ↦ Set.Icc (0 : ℝ) 1 := by
        ext Q; exact ⟨fun h a _ b _ ↦ h a b, fun h a b ↦ h a trivial b trivial⟩
      rw [this]; exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hK_closed : IsClosed K := by
      have : K = (⋂ a : Fin q, ⋂ b : Fin q, {Q : M_space | 0 ≤ Q a b ∧ Q a b ≤ 1}) ∩
          (⋂ a : Fin q, ⋂ b : Fin q, {Q : M_space | Q a b = Q b a}) ∩
          (⋂ a : Fin q, {Q : M_space | Q a a = 0}) := by ext Q; simp [K, and_assoc]
      rw [this]
      exact ((isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
        (isClosed_le continuous_const (hcoord a b)).inter
        (isClosed_le (hcoord a b) continuous_const)).inter
        (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
          isClosed_eq (hcoord a b) (hcoord b a))).inter
        (isClosed_iInter fun a ↦ isClosed_eq (hcoord a a) continuous_const)
    have hK_comp : IsCompact K := hbox.of_isClosed_subset hK_closed (fun Q hQ a b ↦ hQ.1 a b)
    have hcond_closed : IsClosed {Q : M_space |
        (∃ a : Fin q, |∑ b : Fin q, Q a b - 1 / (q : ℝ)| ≥ ε) ∨
        (∃ a b : Fin q, a ≠ b ∧ |Q a b - 1 / ((q : ℝ) * ((q : ℝ) - 1))| ≥ ε)} := by
      have : {Q : M_space | (∃ a : Fin q, |∑ b : Fin q, Q a b - 1 / (q : ℝ)| ≥ ε) ∨
          (∃ a b : Fin q, a ≠ b ∧ |Q a b - 1 / ((q : ℝ) * ((q : ℝ) - 1))| ≥ ε)} =
          (⋃ a : Fin q, {Q : M_space | ε ≤ |∑ b : Fin q, Q a b - 1 / (q : ℝ)|}) ∪
          (⋃ a : Fin q, ⋃ b : Fin q, ⋃ (_ : a ≠ b),
            {Q : M_space | ε ≤ |Q a b - 1 / ((q : ℝ) * ((q : ℝ) - 1))|}) := by ext Q; simp
      rw [this]
      exact (isClosed_iUnion_of_finite fun a ↦ isClosed_le continuous_const
        (((continuous_finsetSum _ fun b _ ↦ hcoord a b).sub continuous_const).abs)).union
        (isClosed_iUnion_of_finite fun a ↦ isClosed_iUnion_of_finite fun b ↦
          isClosed_iUnion_of_finite fun _ ↦ isClosed_le continuous_const
            (((hcoord a b).sub continuous_const).abs))
    exact hK_comp.of_isClosed_subset (hK_closed.inter hcond_closed) Set.inter_subset_left
  have hex_γ : ∃ γ > 0, ∀ Q ∈ Aε, γ ≤ F Q := by
    by_cases hne : Aε.Nonempty
    · obtain ⟨Q₀, hQ₀, hmin⟩ := hAε_compact.exists_isMinOn hne hF_cont.continuousOn
      exact ⟨F Q₀, hF_pos_on Q₀ hQ₀, fun Q hQ ↦ hmin hQ⟩
    · exact ⟨1, zero_lt_one, fun Q hQ ↦ False.elim (hne ⟨Q, hQ⟩)⟩
  obtain ⟨γ, hγ, hγ_le⟩ := hex_γ
  have hrow_eq {n : ℕ} (hn : 1 ≤ n) (p : RegPairing d n × (Fin n → Fin q)) (a : Fin q) :
      ∑ b : Fin q, edgeColorFreq p.1 p.2 a b = (vertexSpinCount p.2 a : ℝ) / (n : ℝ) := by
    have hfib : ∑ b : Fin q, halfEdgeEdgeCount (fun h ↦ p.2 h.1) p.1 a b =
        d * vertexSpinCount p.2 a := by
      rw [show ∑ b : Fin q, halfEdgeEdgeCount (fun h ↦ p.2 h.1) p.1 a b =
          #(Finset.univ.filter fun h : RegHalfEdge d n ↦ p.2 h.1 = a) by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun h : RegHalfEdge d n ↦ p.2 (p.1 h).1)
          (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
        exact Finset.sum_congr rfl fun b _ ↦ congrArg Finset.card (by ext h; simp),
        show (Finset.univ.filter fun h : RegHalfEdge d n ↦ p.2 h.1 = a) =
          (Finset.univ.filter fun v : Fin n ↦ p.2 v = a).sigma (fun _ ↦ Finset.univ) by
          ext ⟨v, k⟩; simp,
        Finset.card_sigma, Finset.sum_const, smul_eq_mul, Finset.card_fin, mul_comm]; rfl
    unfold edgeColorFreq; rw [← Finset.sum_div, ← Nat.cast_sum, hfib]; push_cast
    field_simp [Nat.cast_ne_zero.mpr (by omega : d ≠ 0), Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
  have hF_tendsto : Tendsto (fun n ↦ ∫ p, F (edgeColorFreq p.1 p.2) ∂quenchedColoringMeasure d n q)
      (admissibleFilter d) (𝓝 0) := by
    have hsum_v : Tendsto (fun n ↦ ∑ a : Fin q,
        ∫ p, ((vertexSpinCount p.2 a : ℝ) / (n : ℝ) - 1 / (q : ℝ)) ^ 2
          ∂quenchedColoringMeasure d n q) (admissibleFilter d) (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun a _ ↦
        vertexSpinCount_l2_tendsto_zero hd hq hcol hrs a
    have htot := hsum_v.add (edgeDetResidual_tendsto_zero hd hq hcol hrs)
    rw [add_zero] at htot
    refine htot.congr' ?_
    filter_upwards [Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 1)]
      with n hn1
    simp_rw [integral_quenchedColoringMeasure, F, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun a _ ↦ by rw [hrow_eq hn1 p a]
  have hub : ∀ᶠ n in admissibleFilter d,
      (quenchedColoringMeasure d n q).real {p : RegPairing d n × (Fin n → Fin q) |
          (∃ a : Fin q, |(vertexSpinCount p.2 a : ℝ) / (n : ℝ) - 1 / (q : ℝ)| ≥ ε) ∨
          (∃ a b : Fin q, a ≠ b ∧
            |edgeColorFreq p.1 p.2 a b - 1 / ((q : ℝ) * ((q : ℝ) - 1))| ≥ ε)} ≤
        γ⁻¹ * ∫ p, F (edgeColorFreq p.1 p.2) ∂quenchedColoringMeasure d n q := by
    filter_upwards [Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 1)]
      with n hn1
    classical
    rw [quenchedColoringMeasure_real, integral_quenchedColoringMeasure, Finset.mul_sum]
    rw [Finset.sum_filter]; refine Finset.sum_le_sum fun p _ ↦ ?_
    simp only [Set.mem_ofPred_eq]
    by_cases hp : p.1 ∈ simpleColorablePairingsFinset d n q ∧ IsProperPairingColoring p.1 p.2
    · by_cases hev : (∃ a : Fin q, |(vertexSpinCount p.2 a : ℝ) / (n : ℝ) - 1 / (q : ℝ)| ≥ ε) ∨
          (∃ a b : Fin q, a ≠ b ∧
            |edgeColorFreq p.1 p.2 a b - 1 / ((q : ℝ) * ((q : ℝ) - 1))| ≥ ε)
      · rw [ite_eq_left hev]
        have hmP := (Finset.mem_filter.mp (Finset.mem_filter.mp hp.1).1).2.isPairing
        have hQmem : edgeColorFreq p.1 p.2 ∈ Aε := by
          refine ⟨⟨fun a b ↦ edgeColorFreq_bounds p.1 p.2 a b,
            fun a b ↦ by unfold edgeColorFreq; rw [halfEdgeEdgeCount_symm hmP],
            fun a ↦ by
              unfold edgeColorFreq halfEdgeEdgeCount
              rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun h _ ⟨h1, h2⟩ ↦
                hp.2 h (h1.trans h2.symm))]; simp⟩, ?_⟩
          rcases hev with ⟨a, ha⟩ | h2
          · left; exact ⟨a, by rwa [hrow_eq hn1 p a]⟩
          · right; exact h2
        have hle := hγ_le _ hQmem
        have h1 : 1 ≤ γ⁻¹ * F (edgeColorFreq p.1 p.2) := by
          rw [← inv_mul_cancel₀ hγ.ne']; exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hγ.le)
        calc quenchedColoringPMF d n q p = quenchedColoringPMF d n q p * 1 := (mul_one _).symm
          _ ≤ quenchedColoringPMF d n q p * (γ⁻¹ * F (edgeColorFreq p.1 p.2)) :=
              mul_le_mul_of_nonneg_left h1 (quenchedColoringPMF_nonneg d n q p)
          _ = γ⁻¹ * (quenchedColoringPMF d n q p * F (edgeColorFreq p.1 p.2)) := by ring
      · rw [ite_eq_right hev]
        exact mul_nonneg (inv_nonneg.mpr hγ.le)
          (mul_nonneg (quenchedColoringPMF_nonneg d n q p) (hF_nn _))
    · simp [quenchedColoringPMF, hp]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hub
    (by simpa using hF_tendsto.const_mul γ⁻¹)

end EdgeTypeConcentration

end Papers.arxiv_2610_40510
