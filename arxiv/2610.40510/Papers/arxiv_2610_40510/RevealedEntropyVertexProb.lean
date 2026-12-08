module

public import Papers.arxiv_2610_40510.RevealedEntropyVertexDecomp
public import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Revealed Entropy — Vertex Degree-Split Asymptotics and Size-Biased Identities

This file provides the quantitative unplanted degree-split probability asymptotics (`q_{(k, l)}`)
and exact size-biased vertex-addition identities used in Step 2(b) of Appendix E.3 of
Chen–Wang–Zhang, *Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking
Threshold* (arXiv:2610.40510v2):

1. `VertexPairProbAsymptotics`:
   - `sum_vertexPairProb_eq_one`: `∑ b ∈ validPairs d, vertexPairProb d n K b.1 b.2 = 1`.
   - `vertexPairProb_loop_le`: self-loop probability bound `q_{(k, l)} ≤ C_loop / n` for `k ≥ 1`.
   - `vertexPairProb_loopfree_approx`: loop-free approximation
     `|q_{(0, l)} - binomPMF d θ l| ≤ C * (log n / √n)` uniformly on `binomWindow n (d * n + d) θ`.
2. `VertexAdditionIdentities`:
   - `vertexReweightH`, `vertexIncTermGen`, `vertexReweightH_nonneg_and_le`,
     `abs_vertexIncTermGen_le`.
   - `vertex_firstMoment_decomp`: exact decomposition of `partialFirstMoment d (n + 1) K bk t`.
   - `vertex_sizebiased_identity`: exact size-biased free-energy identity for vertex addition.
   - `edge_ratio_inv_multi`, `gFreeEnergy_telescope_sub`: multi-step telescoping helpers.
-/

open scoped BigOperators Finset
open MeasureTheory ProbabilityTheory

public section

namespace Papers.arxiv_2610_40510

/-! ### 1. Unplanted Degree-Split Probability Asymptotics (`q_{(k, l)}`) -/

section VertexPairProbAsymptotics

private lemma descFactorial_le_pow (m r : ℕ) : Nat.descFactorial m r ≤ m ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le m r) ih

private lemma sub_pow_le_descFactorial {m r : ℕ} (hr : r ≤ m) :
    (m - r) ^ r ≤ Nat.descFactorial m r := by
  have hgen : ∀ t ≤ r, (m - r) ^ t ≤ Nat.descFactorial m t := fun t => by
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      rw [Nat.descFactorial_succ, pow_succ']
      exact Nat.mul_le_mul (by omega) (ih (by omega))
  exact hgen r le_rfl

private lemma descFactorial_mul_factorial_eq (r m : ℕ) (h : r ≤ m) :
    Nat.descFactorial m r * (m - r).factorial = m.factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ]
    have hsub : m - r = (m - (r + 1)) + 1 := by omega
    have hfac : (m - r) * (m - (r + 1)).factorial = (m - r).factorial := by
      conv_rhs => rw [hsub, Nat.factorial_succ, ← hsub]
    calc (m - r) * Nat.descFactorial m r * (m - (r + 1)).factorial
        = Nat.descFactorial m r * ((m - r) * (m - (r + 1)).factorial) := by ring
      _ = Nat.descFactorial m r * (m - r).factorial := by rw [hfac]
      _ = m.factorial := ih (by omega)

private lemma card_newVertexConf_pos {d k l : ℕ} (h2kl : 2 * k + l ≤ d) :
    0 < #(newVertexConf d k l) := by
  rw [card_newVertexConf_eq d k l h2kl, card_partialPairingFinset_fin_eq]
  exact Nat.mul_pos (card_partialPairingFinset_pos d 1 k (by omega))
    (Nat.descFactorial_pos.mpr (by omega))

/-- Unplanted probabilities `vertexPairProb d n K` sum to `1` over `validPairs d`. -/
theorem sum_vertexPairProb_eq_one {d n K : ℕ} (hKd : d ≤ K) (hK2 : 2 * K ≤ d * n) :
    ∑ b ∈ validPairs d, vertexPairProb d n K b.1 b.2 = 1 := by
  have hprob1 : IsProbabilityMeasure (cmPartialMeasure d (n + 1) K) :=
    isProbabilityMeasure_cmPartialMeasure (by nlinarith)
  have h := cmPartialMeasure_vertex_decomp hKd hK2 (fun _ => (1 : ℝ))
  rw [integral_const, probReal_univ, one_smul] at h
  rw [h]
  refine Finset.sum_congr rfl fun b hb => ?_
  have h2kl : 2 * b.1 + b.2 ≤ d := (Finset.mem_filter.mp hb).2
  have hprob2 : IsProbabilityMeasure (cmPartialMeasure d n (K - b.1 - b.2)) :=
    isProbabilityMeasure_cmPartialMeasure (by omega)
  have hint : ∫ g, ((#(newVertexConf d b.1 b.2) : ℝ)⁻¹ * ∑ _c ∈ newVertexConf d b.1 b.2,
        (#(unmatchedTuples g b.2) : ℝ)⁻¹ * ∑ _e ∈ unmatchedTuples g b.2, (1 : ℝ))
        ∂cmPartialMeasure d n (K - b.1 - b.2) = 1 := by
    have h1 : (1 : ℝ) = ∫ _g, (1 : ℝ) ∂cmPartialMeasure d n (K - b.1 - b.2) := by
      rw [integral_const, probReal_univ, one_smul]
    conv_rhs => rw [h1]
    rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [smul_eq_mul]
    by_cases hg : g ∈ partialPairingFinset (RegHalfEdge d n) (K - b.1 - b.2)
    · have hnc_ne : (#(newVertexConf d b.1 b.2) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (card_newVertexConf_pos h2kl).ne'
      have hu_pos : 0 < #(unmatchedTuples g b.2) := by
        rw [card_unmatchedTuples, card_unmatchedHalfEdges (mem_partialPairingFinset.mp hg)]
        exact Nat.descFactorial_pos.mpr (by omega)
      have hu_ne : (#(unmatchedTuples g b.2) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
      have hinner : (#(unmatchedTuples g b.2) : ℝ)⁻¹ * ∑ _e ∈ unmatchedTuples g b.2, (1 : ℝ) = 1 :=
        by rw [Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hu_ne]
      rw [Finset.sum_congr rfl fun _ _ => hinner, Finset.sum_const, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hnc_ne]
    · have h0 : (cmPartialMeasure d n (K - b.1 - b.2)).real {g} = 0 := by
        rw [cmPartialMeasure, Measure.real, Finset.uniformOn_coe_finset_apply_singleton]
        simp [hg]
      simp [h0]
  rw [hint, mul_one]

/-- Exact closed-form rational formula for `vertexPairProb d n K k l`. -/
private lemma vertexPairProb_eq_descFactorial {d n K k l : ℕ} (hklK : k + l ≤ K)
    (h2kl : 2 * k + l ≤ d) (hK2 : 2 * K ≤ d * n) :
    vertexPairProb d n K k l =
      ((#(newVertexConf d k l) : ℝ) / (l.factorial : ℝ)) *
        ((2 : ℝ) ^ (k + l) * (Nat.descFactorial K (k + l) : ℝ) *
          (Nat.descFactorial (d * n + d - 2 * K) (d - 2 * k - l) : ℝ)) /
        (Nat.descFactorial (d * n + d) d : ℝ) := by
  have hS_eq : d * (n + 1) = d * n + d := by ring
  have hPK_eq : (#(partialPairingFinset (RegHalfEdge d (n + 1)) K) : ℝ) *
      ((2 : ℝ) ^ K * (K.factorial : ℝ) * ((d * n + d - 2 * K).factorial : ℝ)) =
      ((d * n + d).factorial : ℝ) := by
    rw [← hS_eq]; exact_mod_cast card_partialPairingFinset_mul_eq d (n + 1) K (by omega)
  have hPn_eq : (#(partialPairingFinset (RegHalfEdge d n) (K - k - l)) : ℝ) *
      ((2 : ℝ) ^ (K - k - l) * ((K - k - l).factorial : ℝ) *
        ((d * n - 2 * (K - k - l)).factorial : ℝ)) = ((d * n).factorial : ℝ) := by
    exact_mod_cast card_partialPairingFinset_mul_eq d n (K - k - l) (by omega)
  have hfib_eq : (#((partialPairingFinset (RegHalfEdge d (n + 1)) K).filter
        fun g' => loopCount g' = k ∧ extCount g' = l) : ℝ) * (l.factorial : ℝ) =
      (#(partialPairingFinset (RegHalfEdge d n) (K - k - l)) : ℝ) *
        (#(newVertexConf d k l) : ℝ) *
        (Nat.descFactorial (d * n - 2 * (K - k - l)) l : ℝ) := by
    exact_mod_cast card_fiber_mul_factorial (d := d) (n := n) (K := K) (k := k) (l := l) hklK
  have hPK_ne : (#(partialPairingFinset (RegHalfEdge d (n + 1)) K) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_partialPairingFinset_pos d (n + 1) K (by omega)).ne'
  have hK_desc : (Nat.descFactorial K (k + l) : ℝ) * ((K - k - l).factorial : ℝ) =
      (K.factorial : ℝ) := by
    rw [show K - k - l = K - (k + l) by omega]
    exact_mod_cast descFactorial_mul_factorial_eq (k + l) K (by omega)
  have hU_desc : (Nat.descFactorial (d * n - 2 * (K - k - l)) l : ℝ) *
      ((d * n - 2 * (K - k - l) - l).factorial : ℝ) =
      ((d * n - 2 * (K - k - l)).factorial : ℝ) := by
    exact_mod_cast descFactorial_mul_factorial_eq l (d * n - 2 * (K - k - l)) (by omega)
  have hR_desc : (Nat.descFactorial (d * n + d - 2 * K) (d - 2 * k - l) : ℝ) *
      ((d * n - 2 * (K - k - l) - l).factorial : ℝ) = ((d * n + d - 2 * K).factorial : ℝ) := by
    rw [show d * n - 2 * (K - k - l) - l = (d * n + d - 2 * K) - (d - 2 * k - l) by omega]
    exact_mod_cast descFactorial_mul_factorial_eq (d - 2 * k - l) (d * n + d - 2 * K) (by omega)
  have hS_desc : (Nat.descFactorial (d * n + d) d : ℝ) * ((d * n).factorial : ℝ) =
      ((d * n + d).factorial : ℝ) := by
    have h := descFactorial_mul_factorial_eq d (d * n + d) (by omega)
    rw [Nat.add_sub_cancel] at h
    exact_mod_cast h
  have h2pow : (2 : ℝ) ^ K = (2 : ℝ) ^ (K - k - l) * (2 : ℝ) ^ (k + l) := by
    rw [← pow_add, show K - k - l + (k + l) = K by omega]
  have hfac_l : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos l).ne'
  have hfac_Sd : (Nat.descFactorial (d * n + d) d : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
  set B : ℝ := ((d * n).factorial : ℝ) *
    ((2 : ℝ) ^ (K - k - l) * ((K - k - l).factorial : ℝ) *
      ((d * n - 2 * (K - k - l)).factorial : ℝ)) *
    ((d * n - 2 * (K - k - l) - l).factorial : ℝ)
  have hB_ne : B ≠ 0 := by
    have h1 : ((d * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    have h2 : ((K - k - l).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    have h3 : ((d * n - 2 * (K - k - l)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    have h4 : ((d * n - 2 * (K - k - l) - l).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    dsimp only [B]; positivity
  unfold vertexPairProb
  rw [div_eq_iff hPK_ne]
  field_simp [hfac_l, hfac_Sd]
  apply mul_right_cancel₀ hB_ne
  have hL : (#((partialPairingFinset (RegHalfEdge d (n + 1)) K).filter
        fun g' => loopCount g' = k ∧ extCount g' = l) : ℝ) *
      ((l.factorial : ℝ) * (Nat.descFactorial (d * n + d) d : ℝ)) * B =
      (#(newVertexConf d k l) : ℝ) * ((d * n).factorial : ℝ) *
        ((d * n - 2 * (K - k - l)).factorial : ℝ) * ((d * n + d).factorial : ℝ) := by
    calc _ = ((#((partialPairingFinset (RegHalfEdge d (n + 1)) K).filter
              fun g' => loopCount g' = k ∧ extCount g' = l) : ℝ) * (l.factorial : ℝ)) *
            ((2 : ℝ) ^ (K - k - l) * ((K - k - l).factorial : ℝ) *
              ((d * n - 2 * (K - k - l)).factorial : ℝ)) *
            ((d * n - 2 * (K - k - l) - l).factorial : ℝ) *
            ((Nat.descFactorial (d * n + d) d : ℝ) * ((d * n).factorial : ℝ)) := by
              dsimp only [B]; ring
      _ = (#(partialPairingFinset (RegHalfEdge d n) (K - k - l)) : ℝ) *
            ((2 : ℝ) ^ (K - k - l) * ((K - k - l).factorial : ℝ) *
              ((d * n - 2 * (K - k - l)).factorial : ℝ)) *
            ((Nat.descFactorial (d * n - 2 * (K - k - l)) l : ℝ) *
              ((d * n - 2 * (K - k - l) - l).factorial : ℝ)) *
            (#(newVertexConf d k l) : ℝ) * ((d * n + d).factorial : ℝ) := by
              rw [hfib_eq, hS_desc]; ring
      _ = _ := by rw [hPn_eq, hU_desc]; ring
  have hR : (#(newVertexConf d k l) : ℝ) *
      ((2 : ℝ) ^ (k + l) * (Nat.descFactorial K (k + l) : ℝ) *
        (Nat.descFactorial (d * n + d - 2 * K) (d - 2 * k - l) : ℝ)) *
      (#(partialPairingFinset (RegHalfEdge d (n + 1)) K) : ℝ) * B =
      (#(newVertexConf d k l) : ℝ) * ((d * n).factorial : ℝ) *
        ((d * n - 2 * (K - k - l)).factorial : ℝ) * ((d * n + d).factorial : ℝ) := by
    calc _ = (#(newVertexConf d k l) : ℝ) * ((d * n).factorial : ℝ) *
            ((d * n - 2 * (K - k - l)).factorial : ℝ) *
            ((#(partialPairingFinset (RegHalfEdge d (n + 1)) K) : ℝ) *
              (((2 : ℝ) ^ (K - k - l) * (2 : ℝ) ^ (k + l)) *
                ((Nat.descFactorial K (k + l) : ℝ) * ((K - k - l).factorial : ℝ)) *
                ((Nat.descFactorial (d * n + d - 2 * K) (d - 2 * k - l) : ℝ) *
                  ((d * n - 2 * (K - k - l) - l).factorial : ℝ)))) := by dsimp only [B]; ring
      _ = _ := by rw [← h2pow, hK_desc, hR_desc, hPK_eq]
  linarith

/-- Self-loop unplanted probability bound: `q_{(k, l)} ≤ C_loop / n` whenever `k ≥ 1`,
`2 k + l ≤ d`, `k + l ≤ K`, `2 K ≤ d n`, and `1 ≤ n`. -/
theorem vertexPairProb_loop_le {d n K k l : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (h2kl : 2 * k + l ≤ d) (hklK : k + l ≤ K) (hK2 : 2 * K ≤ d * n) :
    vertexPairProb d n K k l ≤ ((d.factorial : ℝ) * (2 * d : ℝ) ^ d) / (n : ℝ) := by
  rw [vertexPairProb_eq_descFactorial hklK h2kl hK2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hS_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd hn)
  have hnc_le : (#(newVertexConf d k l) : ℝ) / (l.factorial : ℝ) ≤ (d.factorial : ℝ) := by
    have h1 : #(newVertexConf d k l) ≤ d.factorial := by
      calc #(newVertexConf d k l)
          = #(partialPairingFinset (Fin d) k) * Nat.descFactorial (d - 2 * k) l :=
            card_newVertexConf_eq d k l h2kl
        _ ≤ #(partialPairingFinset (Fin d) k) * (d - 2 * k).factorial := by
            refine Nat.mul_le_mul_left _ ?_
            have := descFactorial_mul_factorial_eq l (d - 2 * k) (by omega)
            calc Nat.descFactorial (d - 2 * k) l
                ≤ Nat.descFactorial (d - 2 * k) l * (d - 2 * k - l).factorial :=
                  Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
              _ = (d - 2 * k).factorial := this
        _ ≤ #(partialPairingFinset (Fin d) k) * (2 ^ k * k.factorial * (d - 2 * k).factorial) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
        _ = d.factorial := by
            have h := card_partialPairingFinset_mul_eq d 1 k (by omega)
            rw [mul_one, ← card_partialPairingFinset_fin_eq] at h
            exact h
    have hfac1 : (1 : ℝ) ≤ (l.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos l
    calc (#(newVertexConf d k l) : ℝ) / (l.factorial : ℝ)
        ≤ (#(newVertexConf d k l) : ℝ) / 1 :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_one hfac1
      _ = (#(newVertexConf d k l) : ℝ) := div_one _
      _ ≤ (d.factorial : ℝ) := by exact_mod_cast h1
  have hnum_le : (2 : ℝ) ^ (k + l) * (Nat.descFactorial K (k + l) : ℝ) *
      (Nat.descFactorial (d * n + d - 2 * K) (d - 2 * k - l) : ℝ) ≤
      (2 : ℝ) ^ d * ((d * n : ℕ) : ℝ) ^ (d - 1) := by
    have h1 : (2 : ℝ) ^ (k + l) * (Nat.descFactorial K (k + l) : ℝ) ≤
        ((d * n : ℕ) : ℝ) ^ (k + l) := by
      have hdesc : (Nat.descFactorial K (k + l) : ℝ) ≤ (K : ℝ) ^ (k + l) := by
        exact_mod_cast descFactorial_le_pow K (k + l)
      calc (2 : ℝ) ^ (k + l) * (Nat.descFactorial K (k + l) : ℝ)
          ≤ (2 : ℝ) ^ (k + l) * (K : ℝ) ^ (k + l) := mul_le_mul_of_nonneg_left hdesc (by positivity)
        _ = (2 * (K : ℝ)) ^ (k + l) := (mul_pow 2 (K : ℝ) (k + l)).symm
        _ ≤ ((d * n : ℕ) : ℝ) ^ (k + l) :=
            pow_le_pow_left₀ (by positivity) (by exact_mod_cast hK2) _
    have h2 : (Nat.descFactorial (d * n + d - 2 * K) (d - 2 * k - l) : ℝ) ≤
        (2 * ((d * n : ℕ) : ℝ)) ^ (d - 2 * k - l) := by
      have hdesc : (Nat.descFactorial (d * n + d - 2 * K) (d - 2 * k - l) : ℝ) ≤
          ((d * n + d - 2 * K : ℕ) : ℝ) ^ (d - 2 * k - l) := by
        exact_mod_cast descFactorial_le_pow _ _
      refine hdesc.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _)
      have hle : d * n + d - 2 * K ≤ 2 * (d * n) := by
        have : d ≤ d * n := Nat.le_mul_of_pos_right d hn
        omega
      exact_mod_cast hle
    have hpow_le : ((d * n : ℕ) : ℝ) ^ (d - k) ≤ ((d * n : ℕ) : ℝ) ^ (d - 1) :=
      pow_le_pow_right₀ (by exact_mod_cast Nat.mul_pos hd hn : (1 : ℝ) ≤ ((d * n : ℕ) : ℝ))
        (by omega)
    have h2pow : (2 : ℝ) ^ (d - 2 * k - l) ≤ (2 : ℝ) ^ d :=
      pow_le_pow_right₀ one_le_two (by omega)
    calc _ ≤ ((d * n : ℕ) : ℝ) ^ (k + l) * (2 * ((d * n : ℕ) : ℝ)) ^ (d - 2 * k - l) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (d - 2 * k - l) * ((d * n : ℕ) : ℝ) ^ ((k + l) + (d - 2 * k - l)) := by
          rw [mul_pow, pow_add]; ring
      _ = (2 : ℝ) ^ (d - 2 * k - l) * ((d * n : ℕ) : ℝ) ^ (d - k) := by
          rw [show (k + l) + (d - 2 * k - l) = d - k by omega]
      _ ≤ (2 : ℝ) ^ d * ((d * n : ℕ) : ℝ) ^ (d - 1) :=
          mul_le_mul h2pow hpow_le (by positivity) (by positivity)
  have hden_ge : ((d * n : ℕ) : ℝ) ^ d ≤ (Nat.descFactorial (d * n + d) d : ℝ) := by
    have h := sub_pow_le_descFactorial (m := d * n + d) (r := d) (by omega)
    rw [Nat.add_sub_cancel] at h
    exact_mod_cast h
  have hratio : ((2 : ℝ) ^ d * ((d * n : ℕ) : ℝ) ^ (d - 1)) / ((d * n : ℕ) : ℝ) ^ d ≤
      (2 * d : ℝ) ^ d / (n : ℝ) := by
    have hsplit : ((d * n : ℕ) : ℝ) ^ d = ((d * n : ℕ) : ℝ) ^ (d - 1) * ((d * n : ℕ) : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    rw [hsplit, div_eq_mul_inv, mul_inv, ← mul_assoc, mul_assoc ((2 : ℝ) ^ d),
      mul_inv_cancel₀ (pow_pos hS_pos (d - 1)).ne', mul_one, ← div_eq_mul_inv]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h2d : (2 : ℝ) ^ d ≤ (2 * (d : ℝ)) ^ d :=
      pow_le_pow_left₀ zero_le_two (by linarith) d
    have hSn : (n : ℝ) ≤ ((d * n : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left n hd
    exact div_le_div₀ (by positivity) h2d hn_pos hSn
  calc ((#(newVertexConf d k l) : ℝ) / (l.factorial : ℝ)) *
          ((2 : ℝ) ^ (k + l) * (Nat.descFactorial K (k + l) : ℝ) *
            (Nat.descFactorial (d * n + d - 2 * K) (d - 2 * k - l) : ℝ)) /
          (Nat.descFactorial (d * n + d) d : ℝ)
      = ((#(newVertexConf d k l) : ℝ) / (l.factorial : ℝ)) *
          (((2 : ℝ) ^ (k + l) * (Nat.descFactorial K (k + l) : ℝ) *
            (Nat.descFactorial (d * n + d - 2 * K) (d - 2 * k - l) : ℝ)) /
            (Nat.descFactorial (d * n + d) d : ℝ)) := by rw [mul_div_assoc]
    _ ≤ (d.factorial : ℝ) * (((2 : ℝ) ^ d * ((d * n : ℕ) : ℝ) ^ (d - 1)) /
          ((d * n : ℕ) : ℝ) ^ d) := by
        refine mul_le_mul hnc_le ?_ (by positivity) (Nat.cast_nonneg _)
        exact div_le_div₀ (by positivity) hnum_le (pow_pos hS_pos d) hden_ge
    _ ≤ (d.factorial : ℝ) * ((2 * (d : ℝ)) ^ d / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
    _ = ((d.factorial : ℝ) * (2 * d : ℝ) ^ d) / (n : ℝ) := by rw [mul_div_assoc]

private lemma abs_pow_sub_pow_le_of_le_one (r : ℕ) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : |a ^ r - b ^ r| ≤ (r : ℝ) * |a - b| := by
  induction r with
  | zero => simp
  | succ r ih =>
    have halg : a ^ (r + 1) - b ^ (r + 1) = a * (a ^ r - b ^ r) + (a - b) * b ^ r := by
      rw [pow_succ', pow_succ']; ring
    rw [halg]
    have ha_abs : |a| ≤ 1 := by rwa [abs_of_nonneg ha0]
    have hbr : |b ^ r| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hb0 r)]; exact pow_le_one₀ hb0 hb1
    calc |a * (a ^ r - b ^ r) + (a - b) * b ^ r|
        ≤ |a| * |a ^ r - b ^ r| + |a - b| * |b ^ r| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ 1 * ((r : ℝ) * |a - b|) + |a - b| * 1 :=
          add_le_add (mul_le_mul ha_abs ih (abs_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hbr (abs_nonneg _))
      _ = ((r + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

private lemma vertexPairProb_X_bound {d n K l : ℕ} {θ : ℝ} (hd : 1 ≤ d) (hn : 4 ≤ n)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hl : l ≤ d) (hKl : l ≤ K) (h2K : 2 * K ≤ d * n)
    (_hlog_nn : 0 ≤ Real.log (n : ℝ))
    (hinv_le : 1 / (n : ℝ) ≤ Real.log (n : ℝ) / Real.sqrt (n : ℝ))
    (hK_dev : |(2 * (K : ℝ)) / ((d * n : ℕ) : ℝ) - θ| ≤
      3 * (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) :
    let X : ℝ := (2 : ℝ) ^ l * (Nat.descFactorial K l : ℝ) / ((d * n : ℕ) : ℝ) ^ l
    0 ≤ X ∧ X ≤ 1 ∧ |X - θ ^ l| ≤ 5 * (d : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
  intro X
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd (by omega))
  have hX_nn : 0 ≤ X := by dsimp only [X]; positivity
  have hX_hi : X ≤ ((2 * (K : ℝ)) / ((d * n : ℕ) : ℝ)) ^ l := by
    dsimp only [X]; rw [div_pow, mul_pow]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast descFactorial_le_pow K l) (by positivity))
      (by positivity)
  have h2KS_le1 : (2 * (K : ℝ)) / ((d * n : ℕ) : ℝ) ≤ 1 :=
    (div_le_one hS_pos).mpr (by exact_mod_cast h2K)
  have hX_le1 : X ≤ 1 := hX_hi.trans (pow_le_one₀ (by positivity) h2KS_le1)
  have hX_lo : ((2 * ((K - l : ℕ) : ℝ)) / ((d * n : ℕ) : ℝ)) ^ l ≤ X := by
    dsimp only [X]; rw [div_pow, mul_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast sub_pow_le_descFactorial (m := K) (r := l) hKl)
      (by positivity)) (by positivity)
  have hlo_diff : |((2 * ((K - l : ℕ) : ℝ)) / ((d * n : ℕ) : ℝ)) ^ l - θ ^ l| ≤
      5 * (d : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
    have harg_le1 : (2 * ((K - l : ℕ) : ℝ)) / ((d * n : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hS_pos).mpr (by exact_mod_cast (by omega : 2 * (K - l) ≤ d * n))
    have harg_diff : |(2 * ((K - l : ℕ) : ℝ)) / ((d * n : ℕ) : ℝ) - θ| ≤
        5 * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
      have hsub : (2 * ((K - l : ℕ) : ℝ)) / ((d * n : ℕ) : ℝ) - θ =
          ((2 * (K : ℝ)) / ((d * n : ℕ) : ℝ) - θ) - (2 * (l : ℝ)) / ((d * n : ℕ) : ℝ) := by
        rw [Nat.cast_sub hKl]; ring
      rw [hsub]
      have h2lS : (2 * (l : ℝ)) / ((d * n : ℕ) : ℝ) ≤
          2 * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
        have h1 : (2 * (l : ℝ)) / ((d * n : ℕ) : ℝ) ≤ (2 * (d : ℝ)) / ((d * n : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 2 * l ≤ 2 * d)) hS_pos.le
        have h2 : (2 * (d : ℝ)) / ((d * n : ℕ) : ℝ) = 2 * (1 / (n : ℝ)) := by
          push_cast; field_simp [(by positivity : (0 : ℝ) < d).ne', hn_pos.ne']
        rw [h2] at h1; linarith
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (show 0 ≤ 2 * (l : ℝ) / ((d * n : ℕ) : ℝ) by positivity)]; linarith)
    calc _ ≤ (l : ℝ) * |(2 * ((K - l : ℕ) : ℝ)) / ((d * n : ℕ) : ℝ) - θ| :=
          abs_pow_sub_pow_le_of_le_one l (by positivity) harg_le1 hθ0.le hθ1.le
      _ ≤ (d : ℝ) * (5 * (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) :=
          mul_le_mul (by exact_mod_cast hl) harg_diff (abs_nonneg _) (Nat.cast_nonneg d)
      _ = 5 * (d : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by ring
  have hhi_diff : |((2 * (K : ℝ)) / ((d * n : ℕ) : ℝ)) ^ l - θ ^ l| ≤
      5 * (d : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
    calc _ ≤ (l : ℝ) * |(2 * (K : ℝ)) / ((d * n : ℕ) : ℝ) - θ| :=
          abs_pow_sub_pow_le_of_le_one l (by positivity) h2KS_le1 hθ0.le hθ1.le
      _ ≤ (d : ℝ) * (3 * (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) :=
          mul_le_mul (by exact_mod_cast hl) hK_dev (abs_nonneg _) (Nat.cast_nonneg d)
      _ ≤ 5 * (d : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
          have : 0 ≤ (d : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by positivity
          linarith
  exact ⟨hX_nn, hX_le1, abs_le.mpr ⟨by linarith [(abs_le.mp hlo_diff).1],
    by linarith [(abs_le.mp hhi_diff).2]⟩⟩

private lemma vertexPairProb_Y_bound {d n K l : ℕ} {θ : ℝ} (hd : 1 ≤ d) (hn : 4 ≤ n)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hl : l ≤ d) (h2K : 2 * K ≤ d * n)
    (hinv_le : 1 / (n : ℝ) ≤ Real.log (n : ℝ) / Real.sqrt (n : ℝ))
    (hK_dev : |(2 * (K : ℝ)) / ((d * n : ℕ) : ℝ) - θ| ≤
      3 * (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) :
    let Y : ℝ := (Nat.descFactorial (d * n + d - 2 * K) (d - l) : ℝ) /
      (((d * n : ℕ) : ℝ) + (d : ℝ)) ^ (d - l)
    0 ≤ Y ∧ Y ≤ 1 ∧ |Y - (1 - θ) ^ (d - l)| ≤
      5 * (d : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
  intro Y
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd (by omega))
  have hSd_pos : 0 < ((d * n : ℕ) : ℝ) + (d : ℝ) := by positivity
  have hcast_Sd : ((d * n : ℕ) : ℝ) + (d : ℝ) = ((d * n + d : ℕ) : ℝ) := by push_cast; ring
  have hY_nn : 0 ≤ Y := by dsimp only [Y]; positivity
  have hY_hi : Y ≤ (((d * n + d - 2 * K : ℕ) : ℝ) / (((d * n : ℕ) : ℝ) + (d : ℝ))) ^ (d - l) := by
    dsimp only [Y]; rw [div_pow]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast descFactorial_le_pow (d * n + d - 2 * K) (d - l)) (by positivity)
  have harg_hi_le1 : ((d * n + d - 2 * K : ℕ) : ℝ) / (((d * n : ℕ) : ℝ) + (d : ℝ)) ≤ 1 := by
    refine (div_le_one hSd_pos).mpr ?_
    rw [hcast_Sd]; exact_mod_cast Nat.sub_le (d * n + d) (2 * K)
  have hY_le1 : Y ≤ 1 := hY_hi.trans (pow_le_one₀ (by positivity) harg_hi_le1)
  have hY_lo : (((d * n + l - 2 * K : ℕ) : ℝ) / (((d * n : ℕ) : ℝ) + (d : ℝ))) ^ (d - l) ≤ Y := by
    dsimp only [Y]; rw [div_pow]
    have h := sub_pow_le_descFactorial (m := d * n + d - 2 * K) (r := d - l) (by omega)
    rw [show (d * n + d - 2 * K) - (d - l) = d * n + l - 2 * K by omega] at h
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have harg_dev : ∀ m : ℕ, d * n - 2 * K ≤ m → m ≤ d * n + d - 2 * K →
      |(m : ℝ) / (((d * n : ℕ) : ℝ) + (d : ℝ)) - (1 - θ)| ≤
        5 * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
    intro m hmlo hmhi
    have h1 : |(m : ℝ) / (((d * n : ℕ) : ℝ) + (d : ℝ)) -
        ((((d * n : ℕ) : ℝ) - 2 * (K : ℝ)) / ((d * n : ℕ) : ℝ))| ≤ 2 / (n : ℝ) := by
      have hdiff : (m : ℝ) / (((d * n : ℕ) : ℝ) + (d : ℝ)) -
            (((d * n : ℕ) : ℝ) - 2 * (K : ℝ)) / ((d * n : ℕ) : ℝ) =
          (((m : ℝ) - (((d * n : ℕ) : ℝ) - 2 * (K : ℝ))) * ((d * n : ℕ) : ℝ) -
            (((d * n : ℕ) : ℝ) - 2 * (K : ℝ)) * (d : ℝ)) /
            ((((d * n : ℕ) : ℝ) + (d : ℝ)) * ((d * n : ℕ) : ℝ)) := by
        field_simp [hS_pos.ne', hSd_pos.ne']; ring
      rw [hdiff, abs_div, abs_of_pos (mul_pos hSd_pos hS_pos)]
      have hm1 : 0 ≤ (m : ℝ) - (((d * n : ℕ) : ℝ) - 2 * (K : ℝ)) := by
        have hsub : ((d * n : ℕ) : ℝ) - 2 * (K : ℝ) = ((d * n - 2 * K : ℕ) : ℝ) := by
          rw [Nat.cast_sub h2K]; push_cast; ring
        rw [hsub]; exact sub_nonneg.mpr (by exact_mod_cast hmlo)
      have hm2 : (m : ℝ) - (((d * n : ℕ) : ℝ) - 2 * (K : ℝ)) ≤ (d : ℝ) := by
        have hsub : ((d * n : ℕ) : ℝ) + (d : ℝ) - 2 * (K : ℝ) =
            ((d * n + d - 2 * K : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 2 * K ≤ d * n + d)]; push_cast; ring
        have h1' : (m : ℝ) ≤ ((d * n : ℕ) : ℝ) + (d : ℝ) - 2 * (K : ℝ) := by
          rw [hsub]; exact_mod_cast hmhi
        linarith
      have hSK_nn : 0 ≤ ((d * n : ℕ) : ℝ) - 2 * (K : ℝ) := by
        have : (2 * K : ℕ) ≤ d * n := h2K
        have : 2 * (K : ℝ) ≤ ((d * n : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hnum : |((m : ℝ) - (((d * n : ℕ) : ℝ) - 2 * (K : ℝ))) * ((d * n : ℕ) : ℝ) -
          (((d * n : ℕ) : ℝ) - 2 * (K : ℝ)) * (d : ℝ)| ≤ 2 * (d : ℝ) * ((d * n : ℕ) : ℝ) := by
        calc _ ≤ |((m : ℝ) - (((d * n : ℕ) : ℝ) - 2 * (K : ℝ))) * ((d * n : ℕ) : ℝ)| +
                |(((d * n : ℕ) : ℝ) - 2 * (K : ℝ)) * (d : ℝ)| := abs_sub _ _
          _ = ((m : ℝ) - (((d * n : ℕ) : ℝ) - 2 * (K : ℝ))) * ((d * n : ℕ) : ℝ) +
                (((d * n : ℕ) : ℝ) - 2 * (K : ℝ)) * (d : ℝ) := by
              rw [abs_of_nonneg (mul_nonneg hm1 hS_pos.le),
                abs_of_nonneg (mul_nonneg hSK_nn (Nat.cast_nonneg d))]
          _ ≤ (d : ℝ) * ((d * n : ℕ) : ℝ) + ((d * n : ℕ) : ℝ) * (d : ℝ) := by nlinarith
          _ = 2 * (d : ℝ) * ((d * n : ℕ) : ℝ) := by ring
      calc _ ≤ (2 * (d : ℝ) * ((d * n : ℕ) : ℝ)) /
              ((((d * n : ℕ) : ℝ) + (d : ℝ)) * ((d * n : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right hnum (mul_pos hSd_pos hS_pos).le
        _ ≤ (2 * (d : ℝ) * ((d * n : ℕ) : ℝ)) / (((d * n : ℕ) : ℝ) * ((d * n : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hS_pos hS_pos)
              (mul_le_mul_of_nonneg_right (by linarith) hS_pos.le)
        _ = 2 / (n : ℝ) := by
            push_cast; field_simp [(by positivity : (0 : ℝ) < d).ne', hn_pos.ne']
    have h2 : |(((d * n : ℕ) : ℝ) - 2 * (K : ℝ)) / ((d * n : ℕ) : ℝ) - (1 - θ)| =
        |(2 * (K : ℝ)) / ((d * n : ℕ) : ℝ) - θ| := by
      rw [show (((d * n : ℕ) : ℝ) - 2 * (K : ℝ)) / ((d * n : ℕ) : ℝ) - (1 - θ) =
        -((2 * (K : ℝ)) / ((d * n : ℕ) : ℝ) - θ) by field_simp [hS_pos.ne']; ring, abs_neg]
    have h2n : 2 / (n : ℝ) ≤ 2 * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
      rw [show 2 / (n : ℝ) = 2 * (1 / (n : ℝ)) by ring]; linarith
    have htri := abs_sub_le ((m : ℝ) / (((d * n : ℕ) : ℝ) + (d : ℝ)))
      ((((d * n : ℕ) : ℝ) - 2 * (K : ℝ)) / ((d * n : ℕ) : ℝ)) (1 - θ)
    rw [h2] at htri; linarith
  have hhi_diff : |(((d * n + d - 2 * K : ℕ) : ℝ) / (((d * n : ℕ) : ℝ) + (d : ℝ))) ^ (d - l) -
      (1 - θ) ^ (d - l)| ≤ 5 * (d : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
    calc _ ≤ ((d - l : ℕ) : ℝ) *
            |((d * n + d - 2 * K : ℕ) : ℝ) / (((d * n : ℕ) : ℝ) + (d : ℝ)) - (1 - θ)| :=
          abs_pow_sub_pow_le_of_le_one (d - l) (by positivity) harg_hi_le1
            (by linarith) (by linarith)
      _ ≤ (d : ℝ) * (5 * (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) :=
          mul_le_mul (by exact_mod_cast Nat.sub_le d l)
            (harg_dev _ (by omega) le_rfl) (abs_nonneg _) (Nat.cast_nonneg d)
      _ = 5 * (d : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by ring
  have hlo_le1 : ((d * n + l - 2 * K : ℕ) : ℝ) / (((d * n : ℕ) : ℝ) + (d : ℝ)) ≤ 1 := by
    refine (div_le_one hSd_pos).mpr ?_
    rw [hcast_Sd]; exact_mod_cast (by omega : d * n + l - 2 * K ≤ d * n + d)
  have hlo_diff : |(((d * n + l - 2 * K : ℕ) : ℝ) / (((d * n : ℕ) : ℝ) + (d : ℝ))) ^ (d - l) -
      (1 - θ) ^ (d - l)| ≤ 5 * (d : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
    calc _ ≤ ((d - l : ℕ) : ℝ) *
            |((d * n + l - 2 * K : ℕ) : ℝ) / (((d * n : ℕ) : ℝ) + (d : ℝ)) - (1 - θ)| :=
          abs_pow_sub_pow_le_of_le_one (d - l) (by positivity) hlo_le1 (by linarith) (by linarith)
      _ ≤ (d : ℝ) * (5 * (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) :=
          mul_le_mul (by exact_mod_cast Nat.sub_le d l)
            (harg_dev _ (by omega) (by omega)) (abs_nonneg _) (Nat.cast_nonneg d)
      _ = 5 * (d : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by ring
  exact ⟨hY_nn, hY_le1, abs_le.mpr ⟨by linarith [(abs_le.mp hlo_diff).1],
    by linarith [(abs_le.mp hhi_diff).2]⟩⟩

private lemma vertexPairProb_Z_bound {d n l : ℕ} (hd : 1 ≤ d) (hnd : 2 * d + 4 ≤ n) (hl : l ≤ d)
    (hinv_le : 1 / (n : ℝ) ≤ Real.log (n : ℝ) / Real.sqrt (n : ℝ)) :
    let Z : ℝ := (((d * n : ℕ) : ℝ) ^ l * (((d * n : ℕ) : ℝ) + (d : ℝ)) ^ (d - l)) /
      (Nat.descFactorial (d * n + d) d : ℝ)
    |Z - 1| ≤ 2 * (d : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
  intro Z
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd (by omega))
  have hSd_pos : 0 < (Nat.descFactorial (d * n + d) d : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have hcast_Sd : ((d * n + d : ℕ) : ℝ) = ((d * n : ℕ) : ℝ) + (d : ℝ) := by push_cast; ring
  have hSd_lo : ((d * n : ℕ) : ℝ) ^ d ≤ (Nat.descFactorial (d * n + d) d : ℝ) := by
    have h := sub_pow_le_descFactorial (m := d * n + d) (r := d) (by omega)
    rw [Nat.add_sub_cancel] at h; exact_mod_cast h
  have hSd_hi : (Nat.descFactorial (d * n + d) d : ℝ) ≤ (((d * n : ℕ) : ℝ) + (d : ℝ)) ^ d := by
    rw [← hcast_Sd]; exact_mod_cast descFactorial_le_pow (d * n + d) d
  have hnum_lo : ((d * n : ℕ) : ℝ) ^ d ≤
      ((d * n : ℕ) : ℝ) ^ l * (((d * n : ℕ) : ℝ) + (d : ℝ)) ^ (d - l) := by
    calc ((d * n : ℕ) : ℝ) ^ d = ((d * n : ℕ) : ℝ) ^ l * ((d * n : ℕ) : ℝ) ^ (d - l) := by
          rw [← pow_add, Nat.add_sub_of_le hl]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hS_pos.le (by linarith) _) (by positivity)
  have hnum_hi : ((d * n : ℕ) : ℝ) ^ l * (((d * n : ℕ) : ℝ) + (d : ℝ)) ^ (d - l) ≤
      (((d * n : ℕ) : ℝ) + (d : ℝ)) ^ d := by
    calc _ ≤ (((d * n : ℕ) : ℝ) + (d : ℝ)) ^ l * (((d * n : ℕ) : ℝ) + (d : ℝ)) ^ (d - l) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS_pos.le (by linarith) _) (by positivity)
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hl]
  have hZ_lo : (((d * n : ℕ) : ℝ) / (((d * n : ℕ) : ℝ) + (d : ℝ))) ^ d ≤ Z := by
    dsimp only [Z]; rw [div_pow]; exact div_le_div₀ (by positivity) hnum_lo hSd_pos hSd_hi
  have hZ_hi : Z ≤ ((((d * n : ℕ) : ℝ) + (d : ℝ)) / ((d * n : ℕ) : ℝ)) ^ d := by
    dsimp only [Z]; rw [div_pow]
    exact div_le_div₀ (by positivity) hnum_hi (pow_pos hS_pos d) hSd_lo
  have hlow_err : 1 - (((d * n : ℕ) : ℝ) / (((d * n : ℕ) : ℝ) + (d : ℝ))) ^ d ≤
      (d : ℝ) / (n : ℝ) := by
    have h1 := abs_pow_sub_pow_le_of_le_one d (a := 1)
      (b := ((d * n : ℕ) : ℝ) / (((d * n : ℕ) : ℝ) + (d : ℝ)))
      zero_le_one le_rfl (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
    rw [one_pow] at h1
    have hdiff : |1 - ((d * n : ℕ) : ℝ) / (((d * n : ℕ) : ℝ) + (d : ℝ))| =
        (d : ℝ) / (((d * n : ℕ) : ℝ) + (d : ℝ)) := by
      rw [show 1 - ((d * n : ℕ) : ℝ) / (((d * n : ℕ) : ℝ) + (d : ℝ)) =
        (d : ℝ) / (((d * n : ℕ) : ℝ) + (d : ℝ)) by
        field_simp [(by positivity : 0 < ((d * n : ℕ) : ℝ) + (d : ℝ)).ne']; ring,
        abs_of_nonneg (by positivity)]
    rw [hdiff] at h1
    have h2 : (d : ℝ) * ((d : ℝ) / (((d * n : ℕ) : ℝ) + (d : ℝ))) ≤ (d : ℝ) / (n : ℝ) := by
      calc (d : ℝ) * ((d : ℝ) / (((d * n : ℕ) : ℝ) + (d : ℝ)))
          ≤ (d : ℝ) * ((d : ℝ) / ((d * n : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (Nat.cast_nonneg d) hS_pos (by linarith)) (Nat.cast_nonneg d)
        _ = (d : ℝ) / (n : ℝ) := by
            push_cast; field_simp [(by positivity : (0 : ℝ) < d).ne', hn_pos.ne']
    linarith [(abs_le.mp h1).2]
  have hdn_nn : 0 ≤ (d : ℝ) / (n : ℝ) := by positivity
  have hhi_err : ((((d * n : ℕ) : ℝ) + (d : ℝ)) / ((d * n : ℕ) : ℝ)) ^ d - 1 ≤
      2 * (d : ℝ) / (n : ℝ) := by
    have hrat : (((d * n : ℕ) : ℝ) + (d : ℝ)) / ((d * n : ℕ) : ℝ) = 1 + 1 / (n : ℝ) := by
      push_cast; field_simp [(by positivity : (0 : ℝ) < d).ne', hn_pos.ne']
    rw [hrat]
    have hexp : (1 + 1 / (n : ℝ)) ^ d ≤ Real.exp ((d : ℝ) / (n : ℝ)) := by
      calc (1 + 1 / (n : ℝ)) ^ d ≤ (Real.exp (1 / (n : ℝ))) ^ d :=
            pow_le_pow_left₀ (by positivity)
              (by linarith [Real.add_one_le_exp (1 / (n : ℝ))]) d
        _ = Real.exp ((d : ℝ) * (1 / (n : ℝ))) := (Real.exp_nat_mul _ d).symm
        _ = Real.exp ((d : ℝ) / (n : ℝ)) := by rw [mul_one_div]
    have hdn_le : (d : ℝ) / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn_pos zero_lt_two]
      have : (2 * d : ℕ) ≤ n := by omega
      have : (2 : ℝ) * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hexp_lin : Real.exp ((d : ℝ) / (n : ℝ)) ≤ 1 + 2 * (d : ℝ) / (n : ℝ) := by
      have h1 : 1 - (d : ℝ) / (n : ℝ) ≤ Real.exp (-((d : ℝ) / (n : ℝ))) := by
        linarith [Real.add_one_le_exp (-((d : ℝ) / (n : ℝ)))]
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((d : ℝ) / (n : ℝ))).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      have hprod : 1 ≤ (1 - (d : ℝ) / (n : ℝ)) * (1 + 2 * ((d : ℝ) / (n : ℝ))) := by nlinarith
      have h1sub : (1 / 2 : ℝ) ≤ 1 - (d : ℝ) / (n : ℝ) := by linarith
      have : Real.exp ((d : ℝ) / (n : ℝ)) ≤ 1 + 2 * ((d : ℝ) / (n : ℝ)) := by nlinarith
      rwa [← mul_div_assoc] at this
    linarith
  have hdn_rate : 2 * (d : ℝ) / (n : ℝ) ≤
      2 * (d : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
    calc 2 * (d : ℝ) / (n : ℝ) = (2 * (d : ℝ)) * (1 / (n : ℝ)) := by ring
      _ ≤ 2 * (d : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
  have hdn12 : (d : ℝ) / (n : ℝ) ≤ 2 * (d : ℝ) / (n : ℝ) := by
    rw [mul_div_assoc]; linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Loop-free unplanted probability approximation: uniformly over `K ∈ binomWindow n (d * n + d) θ`
and `l ≤ d`, `|q_{(0, l)} - binomPMF d θ l| ≤ C * (log n / √n)`. -/
theorem vertexPairProb_loopfree_approx {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 4 ≤ n₀ ∧
      ∀ n K l : ℕ, n₀ ≤ n → K ∈ binomWindow n (d * n + d) θ → l ≤ d →
        |vertexPairProb d n K 0 l - binomPMF d θ l| ≤
          C * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
  obtain ⟨n₁, _, hadm⟩ := binom_window_admissible hd hθ0 hθ1
  let C : ℝ := (2 ^ d : ℝ) * (12 * (d : ℝ))
  refine ⟨C, by positivity, max n₁ (max (2 * d + 4) 4), by omega, fun n K l hn hK hl => ?_⟩
  have hn_n1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hnd : 2 * d + 4 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hS_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd (by omega))
  have hA := hadm n (d * n + d) K d hn_n1 (by omega) le_rfl hK (by omega)
  have hK_ge_d : d ≤ K := hA.1
  have h2K_le : 2 * K ≤ d * n := by omega
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hneg1 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
        linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      rw [show Real.exp (-1) = Real.exp (-1 / 2) * Real.exp (-1 / 2) by
        rw [← Real.exp_add]; norm_num]; nlinarith
    have hexp1 : Real.exp 1 ≤ (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hneg1 (Real.exp_pos 1).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      exact (by linarith : Real.exp 1 ≤ 4).trans (by exact_mod_cast hn4)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp1
  have hinv_le_rate : 1 / (n : ℝ) ≤ Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
    have hsq_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (n : ℝ) := Real.sqrt_sq hn_pos.le
    calc 1 / (n : ℝ) ≤ 1 / Real.sqrt (n : ℝ) := one_div_le_one_div_of_le hsq_pos hsq_le
      _ ≤ Real.log (n : ℝ) / Real.sqrt (n : ℝ) := div_le_div_of_nonneg_right hlog_ge1 hsq_pos.le
  rw [vertexPairProb_eq_descFactorial (by omega) (by omega) h2K_le]
  have hch : (#(newVertexConf d 0 l) : ℝ) / (l.factorial : ℝ) = (Nat.choose d l : ℝ) := by
    rw [card_newVertexConf_zero d l hl]
    have h1 : Nat.choose d l * l.factorial = Nat.descFactorial d l := by
      have h2 := Nat.choose_mul_factorial_mul_factorial hl
      have h3 := descFactorial_mul_factorial_eq l d hl
      exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (d - l)) (by linarith)
    have hfac_ne : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos l).ne'
    rw [div_eq_iff hfac_ne]; exact_mod_cast h1.symm
  rw [hch, zero_add, mul_zero, Nat.sub_zero, binomPMF]
  have hch_le : (Nat.choose d l : ℝ) ≤ (2 : ℝ) ^ d := by
    have hnat : Nat.choose d l ≤ 2 ^ d := by
      rw [← Nat.sum_range_choose d]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
    exact_mod_cast hnat
  let X : ℝ := (2 : ℝ) ^ l * (Nat.descFactorial K l : ℝ) / ((d * n : ℕ) : ℝ) ^ l
  let Y : ℝ := (Nat.descFactorial (d * n + d - 2 * K) (d - l) : ℝ) /
    (((d * n : ℕ) : ℝ) + (d : ℝ)) ^ (d - l)
  let Z : ℝ := (((d * n : ℕ) : ℝ) ^ l * (((d * n : ℕ) : ℝ) + (d : ℝ)) ^ (d - l)) /
    (Nat.descFactorial (d * n + d) d : ℝ)
  have hSd_pos : 0 < (Nat.descFactorial (d * n + d) d : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have hXYZ_eq : (Nat.choose d l : ℝ) *
      ((2 : ℝ) ^ l * (Nat.descFactorial K l : ℝ) *
        (Nat.descFactorial (d * n + d - 2 * K) (d - l) : ℝ)) /
      (Nat.descFactorial (d * n + d) d : ℝ) = (Nat.choose d l : ℝ) * (X * Y * Z) := by
    dsimp only [X, Y, Z]
    have hSd_pos' : 0 < ((d * n : ℕ) : ℝ) + (d : ℝ) := by positivity
    field_simp [hS_pos.ne', hSd_pos'.ne', hSd_pos.ne']
  rw [hXYZ_eq, mul_assoc (Nat.choose d l : ℝ), ← mul_sub, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  have hK_dev : |(2 * (K : ℝ)) / ((d * n : ℕ) : ℝ) - θ| ≤
      3 * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
    have hwin : |(K : ℝ) - θ * ((d * n + d : ℕ) : ℝ) / 2| ≤
        Real.sqrt (n : ℝ) * Real.log (n : ℝ) := (Finset.mem_filter.mp hK).2
    have hrew : (2 * (K : ℝ)) / ((d * n : ℕ) : ℝ) - θ =
        (2 * ((K : ℝ) - θ * ((d * n + d : ℕ) : ℝ) / 2) + θ * (d : ℝ)) / ((d * n : ℕ) : ℝ) := by
      have hcast : ((d * n + d : ℕ) : ℝ) = ((d * n : ℕ) : ℝ) + (d : ℝ) := by push_cast; ring
      rw [hcast]; field_simp [hS_pos.ne']; ring
    rw [hrew, abs_div, abs_of_pos hS_pos]
    have hnum : |2 * ((K : ℝ) - θ * ((d * n + d : ℕ) : ℝ) / 2) + θ * (d : ℝ)| ≤
        2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) + (d : ℝ) := by
      calc _ ≤ |2 * ((K : ℝ) - θ * ((d * n + d : ℕ) : ℝ) / 2)| + |θ * (d : ℝ)| := abs_add_le _ _
        _ = 2 * |(K : ℝ) - θ * ((d * n + d : ℕ) : ℝ) / 2| + θ * (d : ℝ) := by
            rw [abs_mul, abs_of_pos zero_lt_two,
              abs_of_nonneg (show 0 ≤ θ * (d : ℝ) by positivity)]
        _ ≤ 2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) + (d : ℝ) := by
            have : θ * (d : ℝ) ≤ (d : ℝ) := by nlinarith
            linarith
    have hS_ge_n : (n : ℝ) ≤ ((d * n : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left n hd
    have h1 : (2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ))) / ((d * n : ℕ) : ℝ) ≤
        2 * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith
      calc (2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ))) / ((d * n : ℕ) : ℝ)
          ≤ (2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ))) / (n : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hn_pos hS_ge_n
        _ = (2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ))) /
              (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [Real.mul_self_sqrt hn_pos.le]
        _ = 2 * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by field_simp [hsq_pos.ne']
    have h2 : (d : ℝ) / ((d * n : ℕ) : ℝ) ≤ Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
      have hdS : (d : ℝ) / ((d * n : ℕ) : ℝ) = 1 / (n : ℝ) := by
        push_cast; field_simp [(by positivity : (0 : ℝ) < d).ne', hn_pos.ne']
      rw [hdS]; exact hinv_le_rate
    calc _ ≤ (2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) + (d : ℝ)) / ((d * n : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hnum hS_pos.le
      _ = (2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ))) / ((d * n : ℕ) : ℝ) +
            (d : ℝ) / ((d * n : ℕ) : ℝ) := add_div _ _ _
      _ ≤ 3 * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by linarith
  have hX_bd := vertexPairProb_X_bound hd hn4 hθ0 hθ1 hl (by omega) h2K_le (by linarith)
    hinv_le_rate hK_dev
  have hY_bd := vertexPairProb_Y_bound hd hn4 hθ0 hθ1 hl h2K_le hinv_le_rate hK_dev
  have hZ_bd := vertexPairProb_Z_bound hd hnd hl hinv_le_rate
  have hprod_err : |X * Y * Z - θ ^ l * (1 - θ) ^ (d - l)| ≤
      (12 * (d : ℝ)) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
    have hsplit : X * Y * Z - θ ^ l * (1 - θ) ^ (d - l) =
        X * Y * (Z - 1) + X * (Y - (1 - θ) ^ (d - l)) +
          (X - θ ^ l) * (1 - θ) ^ (d - l) := by ring
    rw [hsplit]
    have hXY_le1 : |X * Y| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg hX_bd.1 hY_bd.1)]; nlinarith [hX_bd.1, hX_bd.2.1, hY_bd.2.1]
    have h1θ_le1 : |(1 - θ) ^ (d - l)| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg (by linarith) _)]
      exact pow_le_one₀ (by linarith) (by linarith)
    have h1 : |X * Y * (Z - 1)| ≤ 2 * (d : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
      rw [abs_mul]
      exact (mul_le_mul hXY_le1 hZ_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h2 : |X * (Y - (1 - θ) ^ (d - l))| ≤
        5 * (d : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
      rw [abs_mul, abs_of_nonneg hX_bd.1]
      exact (mul_le_mul hX_bd.2.1 hY_bd.2.2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h3 : |(X - θ ^ l) * (1 - θ) ^ (d - l)| ≤
        5 * (d : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
      rw [abs_mul]
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith
      exact (mul_le_mul hX_bd.2.2 h1θ_le1 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have htri := (abs_add_le (X * Y * (Z - 1) + X * (Y - (1 - θ) ^ (d - l)))
      ((X - θ ^ l) * (1 - θ) ^ (d - l))).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  calc (Nat.choose d l : ℝ) * |X * Y * Z - θ ^ l * (1 - θ) ^ (d - l)|
      ≤ (2 : ℝ) ^ d * ((12 * (d : ℝ)) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) :=
        mul_le_mul hch_le hprod_err (abs_nonneg _) (by positivity)
    _ = C * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by dsimp only [C]; ring

end VertexPairProbAsymptotics

/-! ### 2. Exact Size-Biased Vertex-Addition Identities -/

section VertexAdditionIdentities

/-- Average vertex reweighting factor `H_{(k,l)}(g, σ)` over unmatched `l`-tuples and `a ~ π`. -/
@[expose] noncomputable def vertexReweightH {d n : ℕ} {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (t : ℝ) (k l : ℕ) (y : RegPairing d n × (Fin n → Ω)) : ℝ :=
  (#(unmatchedTuples y.1 l) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples y.1 l,
    ∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t k l y.2 e a

/-- General `(k, l)` vertex-addition entropy increment term (equals `vertexIncTerm` for `k = 0`). -/
@[expose] noncomputable def vertexIncTermGen (d n j k l : ℕ) {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] [MeasurableSpace Ω] (bk : BetheKernel Ω) (t s : ℝ) : ℝ :=
  ∫ x, ((#(unmatchedTuples x.1.1 l) : ℝ)⁻¹ *
      ∑ e ∈ unmatchedTuples x.1.1 l,
        ((1 - s) * (vertexCondMeanUnrev bk x.1.1 t x.1.2 x.2 k l e *
            Real.log (vertexCondMeanUnrev bk x.1.1 t x.1.2 x.2 k l e)) +
          s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
            (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 k l e a *
              Real.log (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 k l e a))))
    ∂((plantedPartialMeasure d n j bk t).prod (revealMeasure n s))

theorem vertexReweightH_nonneg_and_le {d n k l : ℕ} {Ω : Type*} [Fintype Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    (y : RegPairing d n × (Fin n → Ω)) :
    0 ≤ vertexReweightH bk t k l y ∧
      vertexReweightH bk t k l y ≤ (kernelMax bk t) ^ (k + l) := by
  have hMmax : 0 ≤ kernelMax bk t := zero_le_one.trans (one_le_kernelMax hk)
  have hvw : ∀ e : Fin l → RegHalfEdge d n, ∀ a : Ω,
      0 ≤ vertexWeight bk t k l y.2 e a ∧
        vertexWeight bk t k l y.2 e a ≤ (kernelMax bk t) ^ (k + l) := fun e a => by
    refine ⟨mul_nonneg (pow_nonneg (hk.M_nonneg a a) k)
      (Finset.prod_nonneg fun _ _ => hk.M_nonneg a _), ?_⟩
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (hk.M_nonneg a a) (M_re_le_kernelMax hk a a) k)
      ((Finset.prod_le_prod₀ (fun _ _ => hk.M_nonneg a _)
        (fun _ _ => M_re_le_kernelMax hk a _)).trans_eq (by simp))
      (Finset.prod_nonneg fun _ _ => hk.M_nonneg a _) (pow_nonneg hMmax k)
  have hinner : ∀ e : Fin l → RegHalfEdge d n,
      0 ≤ ∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t k l y.2 e a ∧
        ∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t k l y.2 e a ≤
          (kernelMax bk t) ^ (k + l) := fun e => by
    refine ⟨Finset.sum_nonneg fun a _ => mul_nonneg (hk.π_nonneg a) (hvw e a).1, ?_⟩
    calc ∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t k l y.2 e a
        ≤ ∑ a : Ω, (bk.π (t : ℂ) a).re * (kernelMax bk t) ^ (k + l) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hvw e a).2 (hk.π_nonneg a)
      _ = (kernelMax bk t) ^ (k + l) := by rw [← Finset.sum_mul, hk.π_sum, one_mul]
  unfold vertexReweightH
  refine ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun e _ => (hinner e).1), ?_⟩
  by_cases h0 : #(unmatchedTuples y.1 l) = 0
  · rw [Finset.card_eq_zero.mp h0, Finset.card_empty, Nat.cast_zero, inv_zero, Finset.sum_empty,
      mul_zero]
    positivity
  · have hpos : (0 : ℝ) < (#(unmatchedTuples y.1 l) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    calc (#(unmatchedTuples y.1 l) : ℝ)⁻¹ *
            ∑ e ∈ unmatchedTuples y.1 l,
              ∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t k l y.2 e a
        ≤ (#(unmatchedTuples y.1 l) : ℝ)⁻¹ *
            ∑ _e ∈ unmatchedTuples y.1 l, (kernelMax bk t) ^ (k + l) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => (hinner e).2)
            (inv_nonneg.mpr hpos.le)
      _ = (kernelMax bk t) ^ (k + l) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

theorem abs_vertexIncTermGen_le {d n j k l : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] {bk : BetheKernel Ω} {t s : ℝ}
    (hk : SafeBetheKernel bk t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ha : 0 < partialFirstMoment d n j bk t) :
    |vertexIncTermGen d n j k l bk t s| ≤ 1 + (kernelMax bk t) ^ (2 * (k + l)) := by
  have : IsProbabilityMeasure (plantedPartialMeasure d n j bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha
  have : IsProbabilityMeasure (revealMeasure n s) := isProbabilityMeasure_revealMeasure n hs0 hs1
  let B : ℝ := 1 + (kernelMax bk t) ^ (2 * (k + l))
  have hB_eq : B = 1 + ((kernelMax bk t) ^ (k + l)) ^ 2 := by
    dsimp only [B]; rw [← pow_mul, mul_comm (k + l) 2]
  have hB_nn : 0 ≤ B := by
    have := one_le_kernelMax hk; dsimp only [B]; positivity
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ x, |(#(unmatchedTuples x.1.1 l) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples x.1.1 l,
          ((1 - s) * (vertexCondMeanUnrev bk x.1.1 t x.1.2 x.2 k l e *
              Real.log (vertexCondMeanUnrev bk x.1.1 t x.1.2 x.2 k l e)) +
            s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
              (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 k l e a *
                Real.log (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 k l e a)))|
          ∂((plantedPartialMeasure d n j bk t).prod (revealMeasure n s))
      ≤ ∫ _x, B ∂((plantedPartialMeasure d n j bk t).prod (revealMeasure n s)) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const B) (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        by_cases h0 : #(unmatchedTuples x.1.1 l) = 0
        · rw [Finset.card_eq_zero.mp h0]; simpa using hB_nn
        · have hpos : (0 : ℝ) < (#(unmatchedTuples x.1.1 l) : ℝ) :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
          have heach : ∀ e ∈ unmatchedTuples x.1.1 l,
              |(1 - s) * (vertexCondMeanUnrev bk x.1.1 t x.1.2 x.2 k l e *
                  Real.log (vertexCondMeanUnrev bk x.1.1 t x.1.2 x.2 k l e)) +
                s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
                  (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 k l e a *
                    Real.log (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 k l e a))| ≤ B := by
            intro e _
            have hu := vertexCondMeanUnrev_nonneg_and_le hk x.1.1 x.1.2 x.2 k l e
            have hu_bd : |vertexCondMeanUnrev bk x.1.1 t x.1.2 x.2 k l e *
                Real.log (vertexCondMeanUnrev bk x.1.1 t x.1.2 x.2 k l e)| ≤ B :=
              hB_eq ▸ abs_mul_log_le hu.1 hu.2
            have hr_bd : |∑ a : Ω, (bk.π (t : ℂ) a).re *
                (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 k l e a *
                  Real.log (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 k l e a))| ≤ B := by
              calc _ ≤ ∑ a : Ω, (bk.π (t : ℂ) a).re * B :=
                    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by
                      rw [abs_mul, abs_of_nonneg (hk.π_nonneg a)]
                      have hr := vertexCondMeanRev_nonneg_and_le hk x.1.1 x.1.2 x.2 k l e a
                      exact mul_le_mul_of_nonneg_left (hB_eq ▸ abs_mul_log_le hr.1 hr.2)
                        (hk.π_nonneg a))
                _ = B := by rw [← Finset.sum_mul, hk.π_sum, one_mul]
            calc _ ≤ |(1 - s) * (vertexCondMeanUnrev bk x.1.1 t x.1.2 x.2 k l e *
                    Real.log (vertexCondMeanUnrev bk x.1.1 t x.1.2 x.2 k l e))| +
                  |s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
                    (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 k l e a *
                      Real.log (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 k l e a))| := abs_add_le _ _
              _ = (1 - s) * |vertexCondMeanUnrev bk x.1.1 t x.1.2 x.2 k l e *
                    Real.log (vertexCondMeanUnrev bk x.1.1 t x.1.2 x.2 k l e)| +
                  s * |∑ a : Ω, (bk.π (t : ℂ) a).re *
                    (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 k l e a *
                      Real.log (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 k l e a))| := by
                  rw [abs_mul (1 - s), abs_mul s, abs_of_nonneg (by linarith), abs_of_nonneg hs0]
              _ ≤ (1 - s) * B + s * B := add_le_add
                  (mul_le_mul_of_nonneg_left hu_bd (by linarith))
                  (mul_le_mul_of_nonneg_left hr_bd hs0)
              _ = B := by ring
          calc _ ≤ (#(unmatchedTuples x.1.1 l) : ℝ)⁻¹ *
                  ∑ _e ∈ unmatchedTuples x.1.1 l, B :=
                mul_le_mul_of_nonneg_left
                  ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum heach))
                  (inv_nonneg.mpr hpos.le)
            _ = B := by
                rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    _ = B := by rw [integral_const, probReal_univ, one_smul]

/-- Non-dependent `Fin.snoc` appending a single value `a : α` to `y : Fin n → α`. -/
private def snocConst {n : ℕ} {α : Type*} (y : Fin n → α) (a : α) : Fin (n + 1) → α :=
  Fin.snoc (α := fun _ => α) y a

private lemma snocConst_castSucc {n : ℕ} {α : Type*} (y : Fin n → α) (a : α) (i : Fin n) :
    snocConst y a i.castSucc = y i := by simp [snocConst]

private lemma snocConst_last {n : ℕ} {α : Type*} (y : Fin n → α) (a : α) :
    snocConst y a (Fin.last n) = a := by simp [snocConst]

private lemma snocConst_comp_castSucc {n : ℕ} {α : Type*} (y : Fin n → α) (a : α) :
    snocConst y a ∘ Fin.castSucc = y := funext fun i => snocConst_castSucc y a i

private lemma sum_fin_succ_fun {n : ℕ} {α : Type*} [Fintype α] (f : (Fin (n + 1) → α) → ℝ) :
    ∑ x : Fin (n + 1) → α, f x = ∑ y : Fin n → α, ∑ a : α, f (snocConst y a) := by
  rw [← Fintype.sum_prod_type']
  let e : (Fin n → α) × α ≃ (Fin (n + 1) → α) :=
    { toFun := fun p => snocConst p.1 p.2
      invFun := fun g => (g ∘ Fin.castSucc, g (Fin.last n))
      left_inv := fun ⟨y, a⟩ => Prod.ext (snocConst_comp_castSucc y a) (snocConst_last y a)
      right_inv := fun g => funext fun i =>
        Fin.lastCases (snocConst_last _ _) (fun j => snocConst_castSucc _ _ j) i }
  symm
  exact Fintype.sum_equiv e (fun p => f (snocConst p.1 p.2)) f fun _ => rfl

/-- Exact `partialFirstMoment` decomposition under vertex addition. -/
theorem vertex_firstMoment_decomp {d n K : ℕ} {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hk : SafeBetheKernel bk t) (hKd : d ≤ K) (hK2 : 2 * K ≤ d * n)
    (ha_old : ∀ b ∈ validPairs d, 0 < partialFirstMoment d n (K - b.1 - b.2) bk t) :
    partialFirstMoment d (n + 1) K bk t =
      ∑ b ∈ validPairs d, vertexPairProb d n K b.1 b.2 *
        partialFirstMoment d n (K - b.1 - b.2) bk t *
          ∫ y, vertexReweightH bk t b.1 b.2 y ∂plantedPartialMeasure d n (K - b.1 - b.2) bk t := by
  classical
  conv_lhs => unfold partialFirstMoment
  rw [cmPartialMeasure_vertex_decomp hKd hK2 (fun g' => partialPartitionFn bk g' t)]
  refine Finset.sum_congr rfl fun b hb => ?_
  have h2kl : 2 * b.1 + b.2 ≤ d := (Finset.mem_filter.mp hb).2
  have ha_b := ha_old b hb
  have : IsProbabilityMeasure (plantedPartialMeasure d n (K - b.1 - b.2) bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha_b
  rw [mul_assoc]; congr 1
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [smul_eq_mul]
  by_cases hg : g ∈ partialPairingFinset (RegHalfEdge d n) (K - b.1 - b.2)
  · have hgJ := mem_partialPairingFinset.mp hg
    have hnc_ne : (#(newVertexConf d b.1 b.2) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_newVertexConf_pos h2kl).ne'
    have hconst : ∀ c ∈ newVertexConf d b.1 b.2,
        (#(unmatchedTuples g b.2) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g b.2,
          partialPartitionFn bk (attachNewVertex g c.1 c.2 e) t =
        ∑ σ : Fin n → Ω, partialConfigWeight bk g t σ * vertexReweightH bk t b.1 b.2 (g, σ) := by
      intro c hc
      unfold partialPartitionFn vertexReweightH
      have h1 : ∀ e ∈ unmatchedTuples g b.2,
          ∑ σ' : Fin (n + 1) → Ω, partialConfigWeight bk (attachNewVertex g c.1 c.2 e) t σ' =
          ∑ σ : Fin n → Ω, partialConfigWeight bk g t σ *
            ∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t b.1 b.2 σ e a := fun e he => by
        rw [sum_fin_succ_fun]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [partialConfigWeight_attachNewVertex bk t hgJ hc he (snocConst σ a),
          snocConst_comp_castSucc, snocConst_last]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.mul_sum]; ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      show (cmPartialMeasure d n (K - b.1 - b.2)).real {g} *
          ((#(newVertexConf d b.1 b.2) : ℝ)⁻¹ * ((#(newVertexConf d b.1 b.2) : ℝ) *
            ∑ σ : Fin n → Ω, partialConfigWeight bk g t σ * vertexReweightH bk t b.1 b.2 (g, σ))) =
          (cmPartialMeasure d n (K - b.1 - b.2)).real {g} *
            ∑ σ : Fin n → Ω, partialConfigWeight bk g t σ * vertexReweightH bk t b.1 b.2 (g, σ) by
        rw [← mul_assoc _ (#(newVertexConf d b.1 b.2) : ℝ), inv_mul_cancel₀ hnc_ne, one_mul],
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha_b]
    field_simp [ha_b.ne']
  · have hcm0 : (cmPartialMeasure d n (K - b.1 - b.2)).real {g} = 0 := by
      rw [cmPartialMeasure, Measure.real, Finset.uniformOn_coe_finset_apply_singleton]; simp [hg]
    have hq0 : ∀ σ : Fin n → Ω,
        (plantedPartialMeasure d n (K - b.1 - b.2) bk t).real {(g, σ)} = 0 := fun σ => by
      rw [plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha_b, hcm0]; simp
    simp [hcm0, hq0]

private lemma pinnedFreeEnergy_attachNewVertex_true {d n j k l : ℕ} {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    {g : RegPairing d n} (hg : IsPartialPairingJ g j)
    {c : Equiv.Perm (Fin d) × (Fin l → Fin d)} (hc : c ∈ newVertexConf d k l)
    {e : Fin l → RegHalfEdge d n} (he : e ∈ unmatchedTuples g l)
    (σ : Fin n → Ω) (ξ : Fin n → Bool) (a : Ω)
    (hcw_pos : 0 < partialConfigWeight bk g t σ) (hvw_pos : 0 < vertexWeight bk t k l σ e a) :
    pinnedFreeEnergy bk t (attachNewVertex g c.1 c.2 e, snocConst σ a, snocConst ξ true) =
      pinnedFreeEnergy bk t (g, σ, ξ) + Real.log (vertexCondMeanRev bk g t σ ξ k l e a) := by
  have hpin_pos : 0 < pinnedPartitionFn bk g t σ ξ := pinnedPartitionFn_pos_of_pos hk hcw_pos ξ
  have hpi_pos : 0 < (bk.π (t : ℂ) a).re := hk.π_pos a
  have hrev_pos : 0 < vertexCondMeanRev bk g t σ ξ k l e a := by
    have hg_self : 0 < pinnedGibbsProb bk g t σ ξ σ := by
      unfold pinnedGibbsProb; simp only [hpin_pos.ne', ↓reduceIte, implies_true]
      exact div_pos hcw_pos hpin_pos
    have hle : pinnedGibbsProb bk g t σ ξ σ * vertexWeight bk t k l σ e a ≤
        vertexCondMeanRev bk g t σ ξ k l e a := by
      unfold vertexCondMeanRev
      exact Finset.single_le_sum (f := fun ς => pinnedGibbsProb bk g t σ ξ ς *
        vertexWeight bk t k l ς e a) (fun ς _ => mul_nonneg (pinnedGibbsProb_nonneg hk g σ ξ ς)
        (mul_nonneg (pow_nonneg (hk.M_nonneg a a) k)
          (Finset.prod_nonneg fun _ _ => hk.M_nonneg a _))) (Finset.mem_univ σ)
    exact lt_of_lt_of_le (mul_pos hg_self hvw_pos) hle
  have hZ : pinnedPartitionFn bk (attachNewVertex g c.1 c.2 e) t
      (snocConst σ a) (snocConst ξ true) =
      (bk.π (t : ℂ) a).re * pinnedPartitionFn bk g t σ ξ *
        vertexCondMeanRev bk g t σ ξ k l e a := by
    conv_lhs => unfold pinnedPartitionFn
    rw [Finset.sum_filter, sum_fin_succ_fun]
    have hinner : ∀ ς : Fin n → Ω,
        ∑ a' : Ω, (if ∀ v : Fin (n + 1), snocConst ξ true v = true →
            snocConst ς a' v = snocConst σ a v
          then partialConfigWeight bk (attachNewVertex g c.1 c.2 e) t (snocConst ς a') else 0) =
        if ∀ v : Fin n, ξ v = true → ς v = σ v then
          (bk.π (t : ℂ) a).re * partialConfigWeight bk g t ς * vertexWeight bk t k l ς e a
        else 0 := fun ς => by
      rw [Finset.sum_eq_single a]
      · have hiff : (∀ v : Fin (n + 1), snocConst ξ true v = true →
            snocConst ς a v = snocConst σ a v) ↔ (∀ v : Fin n, ξ v = true → ς v = σ v) := by
          constructor
          · intro h v hv
            have := h v.castSucc (by rw [snocConst_castSucc]; exact hv)
            rwa [snocConst_castSucc, snocConst_castSucc] at this
          · intro h v; refine Fin.lastCases ?_ (fun i hi => ?_) v
            · intro _; rw [snocConst_last, snocConst_last]
            · rw [snocConst_castSucc] at hi ⊢; rw [snocConst_castSucc]; exact h i hi
        simp only [hiff]
        split_ifs
        · rw [partialConfigWeight_attachNewVertex bk t hg hc he (snocConst ς a),
            snocConst_comp_castSucc, snocConst_last]; ring
        · rfl
      · intro a' _ hne
        have hnot : ¬ ∀ v : Fin (n + 1), snocConst ξ true v = true →
            snocConst ς a' v = snocConst σ a v := fun h => by
          have := h (Fin.last n) (snocConst_last ξ true)
          rw [snocConst_last, snocConst_last] at this; exact hne this
        simp [hnot]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [Finset.sum_congr rfl fun ς _ => hinner ς]
    unfold vertexCondMeanRev pinnedGibbsProb
    simp only [hpin_pos.ne', ↓reduceIte, ite_mul, zero_mul, div_mul_eq_mul_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ς _ => ?_
    split_ifs
    · field_simp [hpin_pos.ne']
    · simp
  have hsum_pi : ∑ v ∈ Finset.univ.filter (fun v : Fin (n + 1) => snocConst ξ true v = true),
        Real.log ((bk.π (t : ℂ) (snocConst σ a v)).re) =
      (∑ v ∈ Finset.univ.filter (fun v : Fin n => ξ v = true),
        Real.log ((bk.π (t : ℂ) (σ v)).re)) + Real.log ((bk.π (t : ℂ) a).re) := by
    rw [Finset.sum_filter, Fin.sum_univ_castSucc, Finset.sum_filter]
    simp [snocConst_castSucc, snocConst_last]
  unfold pinnedFreeEnergy
  rw [hZ, Real.log_mul (mul_pos hpi_pos hpin_pos).ne' hrev_pos.ne',
    Real.log_mul hpi_pos.ne' hpin_pos.ne', hsum_pi]; ring

private lemma pinnedFreeEnergy_attachNewVertex_false {d n j k l : ℕ} {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    {g : RegPairing d n} (hg : IsPartialPairingJ g j)
    {c : Equiv.Perm (Fin d) × (Fin l → Fin d)} (hc : c ∈ newVertexConf d k l)
    {e : Fin l → RegHalfEdge d n} (he : e ∈ unmatchedTuples g l)
    (σ : Fin n → Ω) (ξ : Fin n → Bool) (a : Ω)
    (hcw_pos : 0 < partialConfigWeight bk g t σ) (hvw_pos : 0 < vertexWeight bk t k l σ e a) :
    pinnedFreeEnergy bk t (attachNewVertex g c.1 c.2 e, snocConst σ a, snocConst ξ false) =
      pinnedFreeEnergy bk t (g, σ, ξ) + Real.log (vertexCondMeanUnrev bk g t σ ξ k l e) := by
  have hpin_pos : 0 < pinnedPartitionFn bk g t σ ξ := pinnedPartitionFn_pos_of_pos hk hcw_pos ξ
  have hunrev_pos : 0 < vertexCondMeanUnrev bk g t σ ξ k l e := by
    have hg_self : 0 < pinnedGibbsProb bk g t σ ξ σ := by
      unfold pinnedGibbsProb; simp only [hpin_pos.ne', ↓reduceIte, implies_true]
      exact div_pos hcw_pos hpin_pos
    have hrev_pos : 0 < vertexCondMeanRev bk g t σ ξ k l e a := by
      have hle : pinnedGibbsProb bk g t σ ξ σ * vertexWeight bk t k l σ e a ≤
          vertexCondMeanRev bk g t σ ξ k l e a := by
        unfold vertexCondMeanRev
        exact Finset.single_le_sum (f := fun ς => pinnedGibbsProb bk g t σ ξ ς *
          vertexWeight bk t k l ς e a) (fun ς _ => mul_nonneg (pinnedGibbsProb_nonneg hk g σ ξ ς)
          (mul_nonneg (pow_nonneg (hk.M_nonneg a a) k)
            (Finset.prod_nonneg fun _ _ => hk.M_nonneg a _))) (Finset.mem_univ σ)
      exact lt_of_lt_of_le (mul_pos hg_self hvw_pos) hle
    have hle : (bk.π (t : ℂ) a).re * vertexCondMeanRev bk g t σ ξ k l e a ≤
        vertexCondMeanUnrev bk g t σ ξ k l e := by
      unfold vertexCondMeanUnrev
      exact Finset.single_le_sum (f := fun a' => (bk.π (t : ℂ) a').re *
        vertexCondMeanRev bk g t σ ξ k l e a') (fun a' _ => mul_nonneg (hk.π_nonneg a')
        (vertexCondMeanRev_nonneg_and_le hk g σ ξ k l e a').1) (Finset.mem_univ a)
    exact lt_of_lt_of_le (mul_pos (hk.π_pos a) hrev_pos) hle
  have hZ : pinnedPartitionFn bk (attachNewVertex g c.1 c.2 e) t
      (snocConst σ a) (snocConst ξ false) =
      pinnedPartitionFn bk g t σ ξ * vertexCondMeanUnrev bk g t σ ξ k l e := by
    conv_lhs => unfold pinnedPartitionFn
    rw [Finset.sum_filter, sum_fin_succ_fun]
    have hiff : ∀ (ς : Fin n → Ω) (a' : Ω),
        (∀ v : Fin (n + 1), snocConst ξ false v = true → snocConst ς a' v = snocConst σ a v) ↔
        (∀ v : Fin n, ξ v = true → ς v = σ v) := fun ς a' => by
      constructor
      · intro h v hv
        have := h v.castSucc (by rw [snocConst_castSucc]; exact hv)
        rwa [snocConst_castSucc, snocConst_castSucc] at this
      · intro h v; refine Fin.lastCases ?_ (fun i hi => ?_) v
        · intro hf; rw [snocConst_last] at hf; exact absurd hf (by decide)
        · rw [snocConst_castSucc] at hi ⊢; rw [snocConst_castSucc]; exact h i hi
    have h1 : ∑ ς : Fin n → Ω, ∑ a' : Ω,
        (if ∀ v : Fin (n + 1), snocConst ξ false v = true → snocConst ς a' v = snocConst σ a v
          then partialConfigWeight bk (attachNewVertex g c.1 c.2 e) t (snocConst ς a') else 0) =
        ∑ a' : Ω, (bk.π (t : ℂ) a').re * ∑ ς : Fin n → Ω,
          if ∀ v : Fin n, ξ v = true → ς v = σ v then
            partialConfigWeight bk g t ς * vertexWeight bk t k l ς e a' else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ς _ => ?_
      simp only [hiff]
      split_ifs
      · rw [partialConfigWeight_attachNewVertex bk t hg hc he (snocConst ς a'),
          snocConst_comp_castSucc, snocConst_last]; ring
      · ring
    rw [h1]
    unfold vertexCondMeanUnrev vertexCondMeanRev pinnedGibbsProb
    simp only [hpin_pos.ne', ↓reduceIte, ite_mul, zero_mul, div_mul_eq_mul_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun ς _ => ?_
    split_ifs
    · field_simp [hpin_pos.ne']
    · simp
  have hsum_pi : ∑ v ∈ Finset.univ.filter (fun v : Fin (n + 1) => snocConst ξ false v = true),
        Real.log ((bk.π (t : ℂ) (snocConst σ a v)).re) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin n => ξ v = true),
        Real.log ((bk.π (t : ℂ) (σ v)).re) := by
    rw [Finset.sum_filter, Fin.sum_univ_castSucc, Finset.sum_filter]
    simp [snocConst_castSucc, snocConst_last]
  unfold pinnedFreeEnergy
  rw [hZ, Real.log_mul hpin_pos.ne' hunrev_pos.ne', hsum_pi]; ring

/-- Per-`(k, l)` exact size-biased free-energy identity for vertex addition. -/
private lemma vertex_single_pair_freeEnergy_eq {d n j k l : ℕ} {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {bk : BetheKernel Ω}
    {t s c₀ : ℝ} (hk : SafeBetheKernel bk t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h2kl : 2 * k + l ≤ d) (ha : 0 < partialFirstMoment d n j bk t) :
    let G (g' : RegPairing d (n + 1)) : ℝ := ∑ σ' : Fin (n + 1) → Ω, ∑ ξ' : Fin (n + 1) → Bool,
      partialConfigWeight bk g' t σ' * (∏ v : Fin (n + 1), (bernoulliBoolMeasure s).real {ξ' v}) *
        (pinnedFreeEnergy bk t (g', σ', ξ') - c₀)
    (∫ g, ((#(newVertexConf d k l) : ℝ)⁻¹ * ∑ c ∈ newVertexConf d k l,
        (#(unmatchedTuples g l) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g l,
          G (attachNewVertex g c.1 c.2 e)) ∂cmPartialMeasure d n j) =
      partialFirstMoment d n j bk t *
        ((∫ x, vertexReweightH bk t k l x.1 *
            (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) - gFreeEnergy d n j bk t s)
            ∂((plantedPartialMeasure d n j bk t).prod (revealMeasure n s))) +
          (∫ y, vertexReweightH bk t k l y ∂plantedPartialMeasure d n j bk t) *
            (gFreeEnergy d n j bk t s - c₀) +
          vertexIncTermGen d n j k l bk t s) := by
  intro G
  have hprob_q : IsProbabilityMeasure (plantedPartialMeasure d n j bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha
  have hprob_b : IsProbabilityMeasure (bernoulliBoolMeasure s) :=
    isProbabilityMeasure_bernoulliBoolMeasure hs0 hs1
  have hprob_r : IsProbabilityMeasure (revealMeasure n s) :=
    isProbabilityMeasure_revealMeasure n hs0 hs1
  have hmid : (∫ y, vertexReweightH bk t k l y ∂plantedPartialMeasure d n j bk t) *
      (gFreeEnergy d n j bk t s - c₀) =
      ∫ x, vertexReweightH bk t k l x.1 * (gFreeEnergy d n j bk t s - c₀)
        ∂((plantedPartialMeasure d n j bk t).prod (revealMeasure n s)) := by
    rw [integral_prod _ Integrable.of_finite]
    simp only [integral_const, probReal_univ, one_smul, integral_mul_const]
  have hRHS_comb :
      (∫ x, vertexReweightH bk t k l x.1 *
          (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) - gFreeEnergy d n j bk t s)
          ∂((plantedPartialMeasure d n j bk t).prod (revealMeasure n s))) +
        (∫ y, vertexReweightH bk t k l y ∂plantedPartialMeasure d n j bk t) *
          (gFreeEnergy d n j bk t s - c₀) +
        vertexIncTermGen d n j k l bk t s =
      ∫ x, (vertexReweightH bk t k l x.1 * (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) - c₀) +
          (#(unmatchedTuples x.1.1 l) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples x.1.1 l,
            ((1 - s) * (vertexCondMeanUnrev bk x.1.1 t x.1.2 x.2 k l e *
                Real.log (vertexCondMeanUnrev bk x.1.1 t x.1.2 x.2 k l e)) +
              s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
                (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 k l e a *
                  Real.log (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 k l e a))))
        ∂((plantedPartialMeasure d n j bk t).prod (revealMeasure n s)) := by
    rw [hmid, ← integral_add Integrable.of_finite Integrable.of_finite, vertexIncTermGen,
      ← integral_add Integrable.of_finite Integrable.of_finite]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  rw [hRHS_comb, integral_fintype Integrable.of_finite, revealMeasure,
    integral_prod_pi_eq_sum (plantedPartialMeasure d n j bk t)
      (fun _ : Fin n => bernoulliBoolMeasure s),
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [smul_eq_mul]
  by_cases hg : g ∈ partialPairingFinset (RegHalfEdge d n) j
  · have hgJ := mem_partialPairingFinset.mp hg
    have hnc_ne : (#(newVertexConf d k l) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_newVertexConf_pos h2kl).ne'
    have hG_eq : ∀ c ∈ newVertexConf d k l, ∀ e ∈ unmatchedTuples g l,
        G (attachNewVertex g c.1 c.2 e) =
          ∑ ξ : Fin n → Bool, (∏ v : Fin n, (bernoulliBoolMeasure s).real {ξ v}) *
            ∑ σ : Fin n → Ω, partialConfigWeight bk g t σ *
              ((∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t k l σ e a) *
                  (pinnedFreeEnergy bk t (g, σ, ξ) - c₀) +
                (1 - s) * (vertexCondMeanUnrev bk g t σ ξ k l e *
                  Real.log (vertexCondMeanUnrev bk g t σ ξ k l e)) +
                s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
                  (vertexCondMeanRev bk g t σ ξ k l e a *
                    Real.log (vertexCondMeanRev bk g t σ ξ k l e a))) := by
      intro c hc e he
      dsimp only [G]
      rw [sum_fin_succ_fun]; simp_rw [sum_fin_succ_fun (α := Bool)]
      have hsplit_b : ∀ (σ : Fin n → Ω) (a : Ω) (ξ : Fin n → Bool),
          ∑ b_new : Bool, partialConfigWeight bk (attachNewVertex g c.1 c.2 e) t (snocConst σ a) *
            (∏ v : Fin (n + 1), (bernoulliBoolMeasure s).real {snocConst ξ b_new v}) *
            (pinnedFreeEnergy bk t (attachNewVertex g c.1 c.2 e, snocConst σ a,
              snocConst ξ b_new) - c₀) =
          (∏ v : Fin n, (bernoulliBoolMeasure s).real {ξ v}) *
            (partialConfigWeight bk g t σ * (bk.π (t : ℂ) a).re * vertexWeight bk t k l σ e a *
                (pinnedFreeEnergy bk t (g, σ, ξ) - c₀) +
              (1 - s) * (partialConfigWeight bk g t σ * (bk.π (t : ℂ) a).re *
                vertexWeight bk t k l σ e a * Real.log (vertexCondMeanUnrev bk g t σ ξ k l e)) +
              s * ((bk.π (t : ℂ) a).re * (partialConfigWeight bk g t σ *
                vertexWeight bk t k l σ e a *
                Real.log (vertexCondMeanRev bk g t σ ξ k l e a)))) := by
        intro σ a ξ
        rw [Fintype.sum_bool, partialConfigWeight_attachNewVertex bk t hgJ hc he (snocConst σ a),
          snocConst_comp_castSucc, snocConst_last]
        have hprod_t : ∏ v : Fin (n + 1), (bernoulliBoolMeasure s).real {snocConst ξ true v} =
            (∏ v : Fin n, (bernoulliBoolMeasure s).real {ξ v}) * s := by
          rw [Fin.prod_univ_castSucc]
          simp [snocConst_castSucc, snocConst_last, bernoulliBoolMeasure_real_true hs0]
        have hprod_f : ∏ v : Fin (n + 1), (bernoulliBoolMeasure s).real {snocConst ξ false v} =
            (∏ v : Fin n, (bernoulliBoolMeasure s).real {ξ v}) * (1 - s) := by
          rw [Fin.prod_univ_castSucc]
          simp [snocConst_castSucc, snocConst_last, bernoulliBoolMeasure_real_false hs1]
        rw [hprod_t, hprod_f]
        by_cases hcw0 : partialConfigWeight bk g t σ = 0
        · simp [hcw0]
        · by_cases hvw0 : vertexWeight bk t k l σ e a = 0
          · simp [hvw0]
          · have hcw_pos : 0 < partialConfigWeight bk g t σ :=
              lt_of_le_of_ne (hk.partialConfigWeight_nonneg g σ) (Ne.symm hcw0)
            have hvw_pos : 0 < vertexWeight bk t k l σ e a :=
              lt_of_le_of_ne (mul_nonneg (pow_nonneg (hk.M_nonneg a a) k)
                (Finset.prod_nonneg fun _ _ => hk.M_nonneg a _)) (Ne.symm hvw0)
            rw [pinnedFreeEnergy_attachNewVertex_true hk hgJ hc he σ ξ a hcw_pos hvw_pos,
              pinnedFreeEnergy_attachNewVertex_false hk hgJ hc he σ ξ a hcw_pos hvw_pos]; ring
      simp_rw [hsplit_b]
      rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      simp_rw [← Finset.mul_sum]; congr 1
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h3 : ∑ σ : Fin n → Ω, ∑ a : Ω, (bk.π (t : ℂ) a).re * (partialConfigWeight bk g t σ *
            vertexWeight bk t k l σ e a * Real.log (vertexCondMeanRev bk g t σ ξ k l e a)) =
          ∑ a : Ω, (bk.π (t : ℂ) a).re * ∑ σ : Fin n → Ω, partialConfigWeight bk g t σ *
            (vertexCondMeanRev bk g t σ ξ k l e a *
              Real.log (vertexCondMeanRev bk g t σ ξ k l e a)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => by
          rw [← Finset.mul_sum, vertex_mask_fiber_log_rev_eq hk g ξ e a]
      rw [vertex_mask_fiber_log_unrev_eq hk g ξ e, h3]
      have h1 : (∑ σ : Fin n → Ω, ∑ a : Ω, partialConfigWeight bk g t σ * (bk.π (t : ℂ) a).re *
            vertexWeight bk t k l σ e a * (pinnedFreeEnergy bk t (g, σ, ξ) - c₀)) =
          ∑ σ : Fin n → Ω, partialConfigWeight bk g t σ *
            ((∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t k l σ e a) *
              (pinnedFreeEnergy bk t (g, σ, ξ) - c₀)) :=
        Finset.sum_congr rfl fun σ _ => by
          rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      have h2 : (1 - s) * ∑ σ : Fin n → Ω, partialConfigWeight bk g t σ *
            (vertexCondMeanUnrev bk g t σ ξ k l e *
              Real.log (vertexCondMeanUnrev bk g t σ ξ k l e)) =
          ∑ σ : Fin n → Ω, partialConfigWeight bk g t σ *
            ((1 - s) * (vertexCondMeanUnrev bk g t σ ξ k l e *
              Real.log (vertexCondMeanUnrev bk g t σ ξ k l e))) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => by ring
      have h3' : s * ∑ a : Ω, (bk.π (t : ℂ) a).re * ∑ σ : Fin n → Ω, partialConfigWeight bk g t σ *
            (vertexCondMeanRev bk g t σ ξ k l e a *
              Real.log (vertexCondMeanRev bk g t σ ξ k l e a)) =
          ∑ σ : Fin n → Ω, partialConfigWeight bk g t σ *
            (s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
              (vertexCondMeanRev bk g t σ ξ k l e a *
                Real.log (vertexCondMeanRev bk g t σ ξ k l e a))) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun a _ => by ring
      rw [h1, h2, h3', ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun σ _ => by ring
    have hL : (#(newVertexConf d k l) : ℝ)⁻¹ * ∑ c ∈ newVertexConf d k l,
          (#(unmatchedTuples g l) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g l,
            G (attachNewVertex g c.1 c.2 e) =
        (#(unmatchedTuples g l) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g l,
          ∑ ξ : Fin n → Bool, (∏ v : Fin n, (bernoulliBoolMeasure s).real {ξ v}) *
            ∑ σ : Fin n → Ω, partialConfigWeight bk g t σ *
              ((∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t k l σ e a) *
                  (pinnedFreeEnergy bk t (g, σ, ξ) - c₀) +
                (1 - s) * (vertexCondMeanUnrev bk g t σ ξ k l e *
                  Real.log (vertexCondMeanUnrev bk g t σ ξ k l e)) +
                s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
                  (vertexCondMeanRev bk g t σ ξ k l e a *
                    Real.log (vertexCondMeanRev bk g t σ ξ k l e a))) := by
      rw [Finset.sum_congr rfl fun c hc => by
        rw [Finset.sum_congr rfl fun e he => hG_eq c hc e he],
        Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hnc_ne, one_mul]
    rw [hL]
    let term (σ : Fin n → Ω) (ξ : Fin n → Bool) (e : Fin l → RegHalfEdge d n) : ℝ :=
      (cmPartialMeasure d n j).real {g} * (#(unmatchedTuples g l) : ℝ)⁻¹ *
        (∏ v : Fin n, (bernoulliBoolMeasure s).real {ξ v}) * partialConfigWeight bk g t σ *
        ((∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t k l σ e a) *
            (pinnedFreeEnergy bk t (g, σ, ξ) - c₀) +
          (1 - s) * (vertexCondMeanUnrev bk g t σ ξ k l e *
            Real.log (vertexCondMeanUnrev bk g t σ ξ k l e)) +
          s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
            (vertexCondMeanRev bk g t σ ξ k l e a *
              Real.log (vertexCondMeanRev bk g t σ ξ k l e a)))
    have hL' : (cmPartialMeasure d n j).real {g} * ((#(unmatchedTuples g l) : ℝ)⁻¹ *
          ∑ e ∈ unmatchedTuples g l, ∑ ξ : Fin n → Bool,
            (∏ v : Fin n, (bernoulliBoolMeasure s).real {ξ v}) *
            ∑ σ : Fin n → Ω, partialConfigWeight bk g t σ *
              ((∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t k l σ e a) *
                  (pinnedFreeEnergy bk t (g, σ, ξ) - c₀) +
                (1 - s) * (vertexCondMeanUnrev bk g t σ ξ k l e *
                  Real.log (vertexCondMeanUnrev bk g t σ ξ k l e)) +
                s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
                  (vertexCondMeanRev bk g t σ ξ k l e a *
                    Real.log (vertexCondMeanRev bk g t σ ξ k l e a)))) =
        ∑ e ∈ unmatchedTuples g l, ∑ ξ : Fin n → Bool, ∑ σ : Fin n → Ω, term σ ξ e := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun ξ _ =>
        Finset.sum_congr rfl fun σ _ => ?_
      dsimp only [term]
      rw [← Finset.mul_sum]
      ring
    have hR' : partialFirstMoment d n j bk t * ∑ σ : Fin n → Ω,
          (plantedPartialMeasure d n j bk t).real {(g, σ)} *
            ∑ ξ : Fin n → Bool, (∏ v : Fin n, (bernoulliBoolMeasure s).real {ξ v}) *
              (vertexReweightH bk t k l (g, σ) * (pinnedFreeEnergy bk t (g, σ, ξ) - c₀) +
                (#(unmatchedTuples g l) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g l,
                  ((1 - s) * (vertexCondMeanUnrev bk g t σ ξ k l e *
                      Real.log (vertexCondMeanUnrev bk g t σ ξ k l e)) +
                    s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
                      (vertexCondMeanRev bk g t σ ξ k l e a *
                        Real.log (vertexCondMeanRev bk g t σ ξ k l e a)))) =
        ∑ σ : Fin n → Ω, ∑ ξ : Fin n → Bool, ∑ e ∈ unmatchedTuples g l, term σ ξ e := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← mul_assoc, plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha,
        mul_div_cancel₀ _ ha.ne', Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      have hcomb : vertexReweightH bk t k l (g, σ) * (pinnedFreeEnergy bk t (g, σ, ξ) - c₀) +
            (#(unmatchedTuples g l) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g l,
              ((1 - s) * (vertexCondMeanUnrev bk g t σ ξ k l e *
                  Real.log (vertexCondMeanUnrev bk g t σ ξ k l e)) +
                s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
                  (vertexCondMeanRev bk g t σ ξ k l e a *
                    Real.log (vertexCondMeanRev bk g t σ ξ k l e a))) =
          (#(unmatchedTuples g l) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g l,
            ((∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t k l σ e a) *
                (pinnedFreeEnergy bk t (g, σ, ξ) - c₀) +
              (1 - s) * (vertexCondMeanUnrev bk g t σ ξ k l e *
                Real.log (vertexCondMeanUnrev bk g t σ ξ k l e)) +
              s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
                (vertexCondMeanRev bk g t σ ξ k l e a *
                  Real.log (vertexCondMeanRev bk g t σ ξ k l e a))) := by
        unfold vertexReweightH
        rw [mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun e _ => by ring
      rw [hcomb, ← mul_assoc, ← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by dsimp only [term]; ring
    rw [hL', hR']
    calc ∑ e ∈ unmatchedTuples g l, ∑ ξ : Fin n → Bool, ∑ σ : Fin n → Ω, term σ ξ e
        = ∑ e ∈ unmatchedTuples g l, ∑ σ : Fin n → Ω, ∑ ξ : Fin n → Bool, term σ ξ e :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ σ : Fin n → Ω, ∑ e ∈ unmatchedTuples g l, ∑ ξ : Fin n → Bool, term σ ξ e :=
          Finset.sum_comm
      _ = ∑ σ : Fin n → Ω, ∑ ξ : Fin n → Bool, ∑ e ∈ unmatchedTuples g l, term σ ξ e :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · have hcm0 : (cmPartialMeasure d n j).real {g} = 0 := by
      rw [cmPartialMeasure, Measure.real, Finset.uniformOn_coe_finset_apply_singleton]
      simp [hg]
    have hq0 : ∀ σ : Fin n → Ω, (plantedPartialMeasure d n j bk t).real {(g, σ)} = 0 := fun σ => by
      rw [plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha, hcm0]; simp
    simp [hcm0, hq0]

/-- Exact size-biased free-energy identity for vertex addition (Appendix E.3, Step 2(b)). -/
theorem vertex_sizebiased_identity {d n K : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {bk : BetheKernel Ω} {t s : ℝ}
    (hk : SafeBetheKernel bk t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hKd : d ≤ K) (hK2 : 2 * K ≤ d * n)
    (ha_new : 0 < partialFirstMoment d (n + 1) K bk t)
    (ha_old : ∀ b ∈ validPairs d, 0 < partialFirstMoment d n (K - b.1 - b.2) bk t) :
    partialFirstMoment d (n + 1) K bk t *
        (gFreeEnergy d (n + 1) K bk t s - gFreeEnergy d n K bk t s) =
      ∑ b ∈ validPairs d, vertexPairProb d n K b.1 b.2 *
        partialFirstMoment d n (K - b.1 - b.2) bk t *
          ((∫ x, vertexReweightH bk t b.1 b.2 x.1 *
              (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) -
                gFreeEnergy d n (K - b.1 - b.2) bk t s)
              ∂((plantedPartialMeasure d n (K - b.1 - b.2) bk t).prod (revealMeasure n s))) +
            (∫ y, vertexReweightH bk t b.1 b.2 y
              ∂plantedPartialMeasure d n (K - b.1 - b.2) bk t) *
              (gFreeEnergy d n (K - b.1 - b.2) bk t s - gFreeEnergy d n K bk t s) +
            vertexIncTermGen d n (K - b.1 - b.2) b.1 b.2 bk t s) := by
  have hprob_q : IsProbabilityMeasure (plantedPartialMeasure d (n + 1) K bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha_new
  have hprob_b : IsProbabilityMeasure (bernoulliBoolMeasure s) :=
    isProbabilityMeasure_bernoulliBoolMeasure hs0 hs1
  have hprob_r : IsProbabilityMeasure (revealMeasure (n + 1) s) :=
    isProbabilityMeasure_revealMeasure (n + 1) hs0 hs1
  let G (g' : RegPairing d (n + 1)) : ℝ := ∑ σ' : Fin (n + 1) → Ω, ∑ ξ' : Fin (n + 1) → Bool,
    partialConfigWeight bk g' t σ' * (∏ v : Fin (n + 1), (bernoulliBoolMeasure s).real {ξ' v}) *
      (pinnedFreeEnergy bk t (g', σ', ξ') - gFreeEnergy d n K bk t s)
  have hLHS : partialFirstMoment d (n + 1) K bk t *
      (gFreeEnergy d (n + 1) K bk t s - gFreeEnergy d n K bk t s) =
      ∫ g', G g' ∂cmPartialMeasure d (n + 1) K := by
    have h1 : gFreeEnergy d (n + 1) K bk t s - gFreeEnergy d n K bk t s =
        ∫ x, (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) - gFreeEnergy d n K bk t s)
          ∂((plantedPartialMeasure d (n + 1) K bk t).prod (revealMeasure (n + 1) s)) := by
      rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
        one_smul]; rfl
    rw [h1, revealMeasure, integral_prod_pi_eq_sum (plantedPartialMeasure d (n + 1) K bk t)
      (fun _ : Fin (n + 1) => bernoulliBoolMeasure s), Fintype.sum_prod_type,
      integral_fintype Integrable.of_finite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g' _ => ?_
    simp only [smul_eq_mul, G, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ' _ => Finset.sum_congr rfl fun ξ' _ => ?_
    rw [plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha_new]
    field_simp [ha_new.ne']
  rw [hLHS, cmPartialMeasure_vertex_decomp hKd hK2 G]
  refine Finset.sum_congr rfl fun b hb => ?_
  have h2kl : 2 * b.1 + b.2 ≤ d := (Finset.mem_filter.mp hb).2
  rw [vertex_single_pair_freeEnergy_eq hk hs0 hs1 h2kl (ha_old b hb), mul_assoc]

/-- Multi-step inverse ratio bound from one-step ratio estimates. -/
theorem edge_ratio_inv_multi {a : ℕ → ℝ} {j m d : ℕ} {ε : ℝ}
    (hmd : m ≤ d) (hε0 : 0 ≤ ε) (hε_small : 2 * (d : ℝ) * ε ≤ 1 / 2)
    (hpos : ∀ i ≤ m, 0 < a (j + i))
    (hstep : ∀ i < m, |a (j + i + 1) / a (j + i) - 1| ≤ ε) :
    |a j / a (j + m) - 1| ≤ 4 * (d : ℝ) * ε := by
  have hpos0 : 0 < a j := by simpa using hpos 0 (Nat.zero_le m)
  have hfwd : ∀ r ≤ m, |a (j + r) / a j - 1| ≤ 2 * (r : ℝ) * ε := fun r => by
    induction r with
    | zero => intro _; rw [Nat.add_zero, div_self hpos0.ne', sub_self, abs_zero]; simp
    | succ r ih =>
      intro hr
      have h1 := ih (by omega)
      have h2 := hstep r (by omega)
      have hmul_eq : a (j + (r + 1)) / a j =
          (a (j + r) / a j) * (a (j + r + 1) / a (j + r)) := by
        rw [show j + (r + 1) = j + r + 1 by omega]
        field_simp [hpos0.ne', (hpos r (by omega)).ne']
      rw [hmul_eq]
      have halg : (a (j + r) / a j) * (a (j + r + 1) / a (j + r)) - 1 =
          (a (j + r) / a j - 1) * (a (j + r + 1) / a (j + r) - 1) +
            (a (j + r) / a j - 1) + (a (j + r + 1) / a (j + r) - 1) := by ring
      rw [halg]
      have htri := (abs_add_le ((a (j + r) / a j - 1) * (a (j + r + 1) / a (j + r) - 1) +
        (a (j + r) / a j - 1)) (a (j + r + 1) / a (j + r) - 1)).trans
        (add_le_add (abs_add_le _ _) le_rfl)
      rw [abs_mul] at htri
      have hprod : |a (j + r) / a j - 1| * |a (j + r + 1) / a (j + r) - 1| ≤
          (2 * (r : ℝ) * ε) * ε := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      have h2r : 2 * (r : ℝ) * ε ≤ 1 := by
        have hr_le : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : r ≤ d)
        nlinarith
      have hprod' : (2 * (r : ℝ) * ε) * ε ≤ ε := by nlinarith
      push_cast; linarith
  have hfm := hfwd m le_rfl
  have hm_le : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hmd
  have hhalf : (1 / 2 : ℝ) ≤ a (j + m) / a j := by
    have := (abs_le.mp hfm).1; nlinarith
  have hrew : a j / a (j + m) - 1 = -(a (j + m) / a j - 1) / (a (j + m) / a j) := by
    have hposm := (hpos m le_rfl).ne'
    have hratio_ne : a (j + m) / a j ≠ 0 := div_ne_zero hposm hpos0.ne'
    rw [eq_div_iff hratio_ne]
    field_simp [hpos0.ne', hposm]; ring
  rw [hrew, abs_div, abs_neg, abs_of_pos (by linarith : 0 < a (j + m) / a j)]
  calc |a (j + m) / a j - 1| / (a (j + m) / a j)
      ≤ (2 * (m : ℝ) * ε) / (1 / 2) :=
        div_le_div₀ (by positivity) hfm (by positivity) hhalf
    _ = 4 * (m : ℝ) * ε := by ring
    _ ≤ 4 * (d : ℝ) * ε := by nlinarith

/-- Multi-step telescoping of `gFreeEnergy` increments. -/
theorem gFreeEnergy_telescope_sub {d n j m : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] {bk : BetheKernel Ω} {t s δ : ℝ}
    (hstep : ∀ i < m, |gFreeEnergy d n (j + i + 1) bk t s - gFreeEnergy d n (j + i) bk t s -
        edgeIncTerm d n (j + i) bk t s| ≤ δ) :
    |(gFreeEnergy d n j bk t s - gFreeEnergy d n (j + m) bk t s) +
        ∑ i ∈ Finset.range m, edgeIncTerm d n (j + i) bk t s| ≤ (m : ℝ) * δ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ih (fun i hi => hstep i (by omega))
    have h2 := hstep m (by omega)
    rw [Finset.sum_range_succ]
    have halg : (gFreeEnergy d n j bk t s - gFreeEnergy d n (j + (m + 1)) bk t s) +
          ((∑ i ∈ Finset.range m, edgeIncTerm d n (j + i) bk t s) +
            edgeIncTerm d n (j + m) bk t s) =
        ((gFreeEnergy d n j bk t s - gFreeEnergy d n (j + m) bk t s) +
            ∑ i ∈ Finset.range m, edgeIncTerm d n (j + i) bk t s) -
          (gFreeEnergy d n (j + m + 1) bk t s - gFreeEnergy d n (j + m) bk t s -
            edgeIncTerm d n (j + m) bk t s) := by ring
    rw [halg]
    have htri := abs_sub
      ((gFreeEnergy d n j bk t s - gFreeEnergy d n (j + m) bk t s) +
        ∑ i ∈ Finset.range m, edgeIncTerm d n (j + i) bk t s)
      (gFreeEnergy d n (j + m + 1) bk t s - gFreeEnergy d n (j + m) bk t s -
        edgeIncTerm d n (j + m) bk t s)
    push_cast; linarith

end VertexAdditionIdentities

end Papers.arxiv_2610_40510
