module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.LocalSparsity
public import Papers.arxiv_2611_05981.TypicalConnectivity
import Papers.arxiv_2611_05981.LocalSparsityEstimate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# All solutions are connected at low density

A special case of the connectivity conclusion of Theorem 1.1 follows from the
methods in Section 7 alone. At most a quarter as many clauses as variables suffice
for the following argument. Use the local sparsity proof with threshold `|A|/2` for
sets of size at most `n/2`, then match every clause to two private representatives.
The target satisfying those literals works for every pair of solutions.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset

variable {n k m : ℕ}

namespace LocalSparsity

private theorem sparse_exponent {a : ℕ} {L : ℝ} (ha : (32 : ℝ) ≤ a)
    (hk : (32 : ℝ) ≤ k) (hl : 2 / 3 ≤ L) (he : Real.log n = L + Real.log a) :
    (a : ℝ) + a * L + a - (k * L - L) * (2 * a / 4) ≤ -(6 * Real.log n) := by
  have hl' : 0 ≤ L := by linarith
  have h1 := mul_le_mul_of_nonneg_right hk
    (show 0 ≤ L * (a : ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_right ha hl'
  have h3 := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg a : (0 : ℝ) ≤ a)
  linarith only [he, h1, h2, h3, Real.log_le_self (Nat.cast_nonneg a)]

private theorem sparse_layer {a : ℕ} (hk : 32 ≤ k) (hka : k ≤ a) (han : a ≤ n)
    (hm : m ≤ n) (hs : (a : ℝ) ≤ 1 / 2 * n) :
    ∃ t : ℝ, 1 ≤ t ∧ (n.choose a : ℝ) *
      ((1 + (t - 1) * ((a : ℝ) / n) ^ k) ^ m / Real.exp (Real.log t * (2 * a / 4 : ℝ))) ≤
      1 / (n : ℝ) ^ 6 := by
  have hk' : (32 : ℝ) ≤ k := by exact_mod_cast hk
  have ha' : (32 : ℝ) ≤ a := by exact_mod_cast hk.trans hka
  have ha : (0 : ℝ) < a := by linarith
  have hn := ha.trans_le (Nat.cast_le.mpr han)
  have hL : 2 / 3 ≤ Real.log (n / (a : ℝ)) :=
    le_trans (by linarith [Real.log_two_gt_d9] : (2 : ℝ) / 3 ≤ Real.log 2)
      (Real.log_le_log (by norm_num) ((le_div_iff₀ ha).mpr (by linarith)))
  let t := ((n : ℝ) / a) ^ k / (n / (a : ℝ))
  have ht : 1 ≤ t := (one_le_div (by positivity)).mpr
    (le_self_pow₀ ((one_le_div ha).mpr (Nat.cast_le.mpr han)) (by omega))
  have ht' := sub_nonneg.mpr ht
  have hp : (1 + (t - 1) * ((a : ℝ) / n) ^ k) ^ m ≤ Real.exp a := by
    rw [add_comm]
    refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    refine (mul_le_mul (Nat.cast_le.mpr hm)
      (mul_le_mul_of_nonneg_right (sub_le_self t zero_le_one) (by positivity))
      (by positivity) (by positivity)).trans ?_
    unfold t
    rw [div_pow, div_pow]
    exact le_of_eq (by field_simp)
  refine ⟨t, ht, ?_⟩
  rw [← mul_div_assoc]
  refine (div_le_div_of_nonneg_right (mul_le_mul (choices ha hn han)
    hp (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  have htlog : Real.log t = k * Real.log (n / (a : ℝ)) - Real.log (n / (a : ℝ)) := by
    unfold t
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
  rw [← Real.exp_add, ← Real.exp_sub, htlog]
  have he : Real.log n = Real.log (n / (a : ℝ)) + Real.log a := by
    rw [Real.log_div hn.ne' ha.ne', sub_add_cancel]
  refine (Real.exp_monotone (sparse_exponent ha' hk' hL he)).trans ?_
  rw [Real.exp_neg, ← Nat.cast_ofNat (n := 6), Real.exp_nat_mul, Real.exp_log hn, one_div]

end LocalSparsity

open scoped Classical in
/-- A sparsity bound at the larger fixed cutoff needed for the low-density corollary. -/
theorem IndependentUniformScopes.half_sparse {Ω : Type*} [Fintype Ω]
    {μ : Ω → ℝ} {F : Ω → Formula n m} (h : IndependentUniformScopes μ F k)
    (hk : 32 ≤ k) (hkn : k ≤ n) (hm : m ≤ n) :
    (∑ ω with ¬LocalSparsity (F ω) 4 (1 / 2), μ ω) ≤ 1 / (2 * (n : ℝ) ^ 4) := by
  refine h.of_layers (by omega) 4 _ ?_
  intro a hka han hs
  obtain ⟨t, ht, hbound⟩ := LocalSparsity.sparse_layer hk hka han hm hs
  have hcard : (powersetCard a (univ : Finset (Fin n))).card = n.choose a := by
    rw [card_powersetCard, card_fin]
  refine le_trans ?_ hbound
  rw [← hcard, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun A hA ↦ ?_
  simpa only [(mem_powersetCard.mp hA).2, Nat.cast_ofNat] using
    h.retained_tail_at (by decide : 0 < 4) (by omega) hkn A ht

namespace PairMatching

variable {F : Formula n m} (M : PairMatching F univ)

/-- A common target setting the two reserved literals of each clause to true. -/
def target : Assignment n := fun v ↦ decide (∃ j, v ∈ M.pairs j ∧ (F j).sign v = true)

theorem target_true (j : Fin m) : M.pairs j ⊆ sat (F j) M.target := by
  intro v hv
  refine mem_sat.mpr ⟨M.within j (mem_univ _) hv, ?_⟩
  cases he : (F j).sign v with
  | true => exact decide_eq_true ⟨j, hv, he⟩
  | false =>
    apply decide_eq_false
    rintro ⟨i, hi, hit⟩
    obtain rfl := M.unique i (mem_univ _) j (mem_univ _) v hi hv
    exact Bool.false_ne_true (he.symm.trans hit)

theorem target_repair : IsRepair F ∅ M.target ∅ univ M.target := by
  let A := M.allocation (agreesOutside_univ M.target M.target) (fun _ _ ↦ mem_univ _)
    (fun j _ ↦ M.target_true j)
  exact A.isRepair (by intro j hj; simp at hj) (empty_subset _)

theorem connect_all (x y : Assignment n) (hx : x ∈ solutions F univ)
    (hy : y ∈ solutions F univ) :
    ∃ w, findPath F univ x y M.target = some w ∧ SatisfyingPath F univ x y w ∧
      w.length = hammingDist x M.target + hammingDist y M.target ∧ w.length ≤ 2 * n := by
  simpa only [card_fin] using findPath_correct M.target_repair
    (mem_solutions.mp hx) (mem_solutions.mp hy) (agreesOutside_univ _ _) (agreesOutside_univ _ _)

end PairMatching

/-- One matching and one satisfying target work simultaneously for all endpoints. -/
def CommonTarget (F : Formula n m) : Prop :=
  ∃ M : PairMatching F univ, M.target ∈ solutions F univ ∧
    ∀ x ∈ solutions F univ, ∀ y ∈ solutions F univ,
      ∃ w, findPath F univ x y M.target = some w ∧ SatisfyingPath F univ x y w ∧
        w.length ≤ 2 * n

theorem CommonTarget.typical {F : Formula n m} (h : CommonTarget F) (hn : 0 < n) :
    Typical F (fun _ _ ↦ 1) (2 * n) := by
  obtain ⟨M, hm, hw⟩ := h
  have hs : (solutions F univ).Nonempty := ⟨_, hm⟩
  refine typical_of_pairFailure hn hs (fun _ _ _ _ ↦ ⟨zero_le_one, le_rfl⟩) ?_ ?_
  · intro x hx y hy _
    obtain ⟨w, _, hp, hl⟩ := hw x hx y hy
    exact ⟨w, hp, hl⟩
  · have hpos : 0 < ((solutions F univ).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
    simp only [pairFailure, hs, ↓reduceIte, sum_const, nsmul_eq_mul, mul_one, sq]
    rw [div_self (mul_pos hpos hpos).ne', sub_self]
    positivity

theorem commonTarget_of_sparse {d : FormulaDraw n k m} (hk : 0 < k) (hm : 4 * m ≤ n)
    (h : LocalSparsity (drawFormula d) 4 (1 / 2)) : CommonTarget (drawFormula d) := by
  have hw : ∀ j ∈ (univ : Finset (Fin m)), ((drawFormula d) j).vars.Nonempty := by
    intro j _
    exact card_pos.mp (hk.trans_eq (mem_powersetCard.mp (d j).1.property).2.symm)
  have hj : 2 * ((univ : Finset (Fin m)).card : ℝ) ≤ 1 / 2 * n := by
    rw [card_fin]
    have : 4 * (m : ℝ) ≤ n := by exact_mod_cast hm
    linarith
  obtain ⟨M⟩ := h.pair_matching le_rfl hw hj
  refine ⟨M, mem_solutions.mpr M.target_repair.target, ?_⟩
  intro x hx y hy
  obtain ⟨w, hw, hp, _, hl⟩ := M.connect_all x y hx hy
  exact ⟨w, hw, hp, hl⟩

open scoped Classical in
/-- Unconditional low-density corollary of the methods of Section 7. The draw
admits a common target for all pairs, hence also the typical-pair guarantee. -/
theorem sparse_connectivity (hk : 32 ≤ k) (hkn : k ≤ n) (hm : 4 * m ≤ n) :
    1 - 1 / (2 * (n : ℝ) ^ 4) ≤
      ∑ d : FormulaDraw n k m with CommonTarget (drawFormula d) ∧
        Typical (drawFormula d) (fun _ _ ↦ 1) (2 * n), drawMass hkn d := by
  have hbad := (drawMass_independentUniformScopes (m := m) hkn).half_sparse hk hkn (by omega)
  have ht := sum_filter_add_sum_filter_not univ
    (fun d : FormulaDraw n k m ↦ LocalSparsity (drawFormula d) 4 (1 / 2)) (drawMass hkn)
  rw [sum_drawMass] at ht
  refine le_trans (b := ∑ d : FormulaDraw n k m with
    LocalSparsity (drawFormula d) 4 (1 / 2), drawMass hkn d) (by linarith only [ht, hbad]) ?_
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ ↦ (drawMass_pos hkn d).le)
  intro d hd
  have h := commonTarget_of_sparse (d := d) (by omega) hm (mem_filter.mp hd).2
  exact mem_filter.mpr ⟨mem_univ _, h, h.typical (by omega)⟩

/-- Every variable can be flipped at the common target. -/
theorem PairMatching.target_neighbor {F : Formula n m} (M : PairMatching F univ)
    (v : Fin n) : BooleanFunction.flipCoord v M.target ∈ solutions F univ := by
  refine mem_solutions.mpr ((satisfies_flip_iff M.target_repair.target v).mpr ?_)
  intro j hj hforce
  have hs := card_le_card (M.target_true j)
  rw [M.size j hj, show sat (F j) M.target = {v} from hforce, card_singleton] at hs
  omega

/-- A nonempty instance of the low-density conclusion with positive clause
density and distinct solution endpoints, simultaneously for every width. -/
theorem sparse_connectivity_witness (hk : 32 ≤ k) :
    ∃ (d : FormulaDraw (4 * k) k k) (x y : Assignment (4 * k)),
      x ≠ y ∧ x ∈ drawSolutions d ∧ y ∈ drawSolutions d ∧ CommonTarget (drawFormula d) := by
  classical
  have hn : k ≤ 4 * k := by omega
  have hp := sparse_connectivity hk hn (m := k) le_rfl
  have hn' : (1 : ℝ) ≤ ↑(4 * k : ℕ) := by exact_mod_cast (show 1 ≤ 4 * k by omega)
  have hden : (1 : ℝ) < 2 * (↑(4 * k : ℕ) : ℝ) ^ 4 := by
    linarith [one_le_pow₀ hn' (n := 4)]
  have hpos := lt_of_lt_of_le
    (sub_pos.mpr (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hden)) hp
  obtain ⟨d, hd, _⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  have ht := (mem_filter.mp hd).2.1
  obtain ⟨M, hm, hw⟩ := ht
  let v : Fin (4 * k) := ⟨0, by omega⟩
  refine ⟨d, M.target, BooleanFunction.flipCoord v M.target, ?_, hm,
    M.target_neighbor v, M, hm, hw⟩
  intro he
  have h := congrFun he v
  simp at h

end

end Papers.arxiv_2611_05981
