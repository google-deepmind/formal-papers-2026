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

public import Papers.arxiv_2611_05981.EscapeConcentration
public import Papers.arxiv_2611_05981.EscapeScore
public import Papers.arxiv_2611_05981.EscapeThin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# From expected root scores to the high-flow set

The score only reads clauses having one or two true literals. We preserve the
Poisson intensity of each such signed clause and fill the remaining probability
with a clause that has no effect. This permits a single concentration estimate
at intensity `k² + 1` per variable, uniformly over the original clause count.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

open Filter Finset Augmentation Connectivity ProbabilityTheory
open scoped NNReal

variable {n k m L D : ℕ}

/-- Poisson padding preserves expectations of bounded scores unaffected
by insertions outside the retained class. -/
theorem pad_bounded {C : Type} [Fintype C] {w v : C → ℝ} {r s : ℝ≥0}
    {P : C → Prop} {F : Multiset C → ℝ} (hn : 0 < n)
    (hw : ∀ c, 0 ≤ w c) (hw' : ∑ c, w c = 1) (hv : ∀ c, 0 ≤ v c) (hv' : ∑ c, v c = 1)
    (he : ∀ c, P c → (r : ℝ) * w c = (s : ℝ) * v c)
    (hf : ∀ S, F S ∈ Set.Icc (0 : ℝ) n) (hi : ∀ S c, ¬P c → F ({c} + S) = F S) :
    (∑' j, (poissonMeasure r).real {j} * fixedMass w F j) =
      ∑' j, (poissonMeasure s).real {j} * fixedMass v F j := by
  have hn' : 0 < (n : ℝ) := by positivity
  have h := poisson_pad (F := fun S ↦ F S / n) hw hw' hv hv' he
    (fun S ↦ ⟨div_nonneg (hf S).1 hn'.le, (div_le_one hn').mpr (hf S).2⟩)
    (fun S c hc ↦ by rw [hi S c hc])
  simp only [fixedMass, ← mul_div_assoc, ← sum_div, tsum_div_const] at h
  exact (div_left_inj₀ hn'.ne').mp h

/-- The expected score needed from the planted neighborhoods. The threshold
is one sixteenth of the planted flow target in Theorem 4.8. -/
@[expose] def ScoreMean (hkn : k ≤ n) (m : ℕ) (g : Scores n k) : Prop :=
  ∀ z, 4 * treeTolerance k * n ≤ poissonMass (clauseWeight hkn) (total g z) m

/-- Lower-tail concentration at any threshold separated from the mean by
at least one `k`th of the number of variables. -/
theorem eventual_score_tail_at :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m : ℕ), m ≤ 2 ^ k * n →
      ∀ (L : ℕ), L ≤ ⌈Real.log k ^ 6⌉₊ → ∀ g : Scores n k, MarkedScore L g →
        ∀ z b, b + 1 / (k : ℝ) * n ≤ poissonMass (clauseWeight hkn) (total g z) m →
          poissonMass (clauseWeight hkn) (fun S ↦ if total g z S < b then 1 else 0) m ≤
            Real.exp (-10 * repairScale k ^ 8 * n) := by
  filter_upwards [eventually_ge_atTop 128] with k hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  obtain ⟨hρ, _, hρ'⟩ := repairScale_bounds (k := k) (by omega)
  let ν : ℝ≥0 := (k : ℝ≥0) ^ 2 + 1
  have ht := padded_tail ν (one_le_inv₀ hρ |>.mpr hρ'.le)
    (by positivity : 0 < 1 / (k : ℝ)) (one_div_le_one_div_of_le (by norm_num) hk' |>.trans
      (by norm_num))
  filter_upwards [ht, score_rate hk, eventually_ge_atTop 1] with n ht' hr hn
  intro hkn m hm L hL g hg z b hμ
  obtain ⟨v, hv, hv', he⟩ := active_weights hn hkn hm z
  have he' : ∀ c, active z c → ((m : ℝ≥0) : ℝ) * clauseWeight hkn c =
      ((ν * n : ℝ≥0) : ℝ) * v c := by
    simpa only [ν, NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_pow,
      NNReal.coe_one] using he
  have hw := fun c ↦ (clauseWeight_pos hkn c).le
  have hs := sum_clauseWeight hkn
  have hp := pad_bounded hn hw hs hv hv' he' (hg.bounds z) (fun S c ↦ (hg.insert z S c).1)
  have hmean : b + 1 / (k : ℝ) * n ≤ ∑' j, (poissonMeasure (ν * n)).real {j} *
      fixedMass v (total g z) j := by
    rw [← hp]
    exact hμ
  have htail := ht' v hv hv' (total g z) (hg.bounds z)
    (fun S c ↦ (hg.insert z S c).2.trans (score_cost (by omega) hL)) b hmean
  have htest := poisson_pad (F := fun S ↦ if total g z S < b then 1 else 0)
    hw hs hv hv' he' (fun S ↦ by split <;> simp)
    (fun S c hc ↦ by rw [(hg.insert z S c).1 hc])
  refine htest.le.trans (htail.trans ?_)
  simpa only [ν, NNReal.coe_add, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_one] using hr

/-- Concentration sufficient for Lemma 7.9, from the mean alone for any
bounded local observable satisfying the marked-ball condition. -/
theorem eventual_score_tail :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m : ℕ), m ≤ 2 ^ k * n →
      ∀ (L : ℕ), L ≤ ⌈Real.log k ^ 6⌉₊ → ∀ g : Scores n k, MarkedScore L g →
        ScoreMean hkn m g → ∀ z, poissonMass (clauseWeight hkn)
          (fun S ↦ if total g z S < 3 * treeTolerance k * n then 1 else 0) m ≤
            Real.exp (-10 * repairScale k ^ 8 * n) := by
  filter_upwards [eventual_score_tail_at, eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2]
      with k h hk hl
  filter_upwards [h] with n hn
  intro hkn m hm L hL g hg hμ z
  refine hn hkn m hm L hL g hg z _ (le_trans ?_ (hμ z))
  linarith only [mul_le_mul_of_nonneg_right (inverse_le_tolerance hk hl) (Nat.cast_nonneg n)]

/-- The local update and score properties sufficient for the escape estimate. -/
@[expose] def FlowInput (hkn : k ≤ n) (m D : ℕ) : Prop :=
  ∃ (K : Kernels n k) (L : ℕ) (g : Scores n k), LocalUpdates D K ∧
    L ≤ ⌈Real.log k ^ 6⌉₊ ∧ MarkedScore L g ∧ Dominates D K g ∧ ScoreMean hkn m g

/-- Lemma 7.9 conditional on a local update and a lower bound on the expected
score. All constants in the walk time are chosen before the formula size. -/
theorem eventual_escape_of_flow :
    ∀ᶠ k : ℕ in atTop, ∀ D : ℕ, ∀ᶠ T : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ (hkn : k ≤ n) (m : ℕ), m ≤ 2 ^ k * n → FlowInput hkn m D →
        ∀ t : ℕ, T * n ≤ t → ∀ z, poissonMass (clauseWeight hkn)
          (ConnectEvents.shortRate t k D (repairScale k) (treeTolerance k) z) m ≤
            Real.exp (-4 * repairScale k ^ 10 * n) := by
  filter_upwards [eventual_score_tail, eventual_escape, eventually_ge_atTop 2] with k ht he hk
  intro D
  have hη : 0 < treeTolerance k := by
    have hk' : (1 : ℝ) < k := by exact_mod_cast hk
    rw [treeTolerance, ite_eq_left hk]
    exact div_pos (pow_pos (Real.log_pos hk') _) (by positivity)
  filter_upwards [he _ (flowConstant_pos k D hη) (min_le_left _ _)] with T hT
  filter_upwards [hT, ht] with n hn htail
  intro hkn m hm h
  obtain ⟨K, L, g, hu, hL, hg, hd, hμ⟩ := h
  refine hn hkn m D _ (hu.expansion (by omega) _) ?_
  exact initialMass_of_root_tail hkn g (fun S z i ↦ (hg.unit S z i).2)
    (hd.mem_good hu) (htail hkn m hm L hL g hg hμ)

end

end Papers.arxiv_2611_05981.Escape
