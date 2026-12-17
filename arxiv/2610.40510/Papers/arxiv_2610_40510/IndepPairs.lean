module

/-
Formalization of Lemma 4.28 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.IndepCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting pairs by their empirical profiles

Every pair of independent sets gives an assignment of four spins. The
fixed sizes determine its vertex probabilities up to the overlap, and the
edge probabilities are supported on the allowed types. Grouping by profile
therefore restricts the second moment to a polynomial number of terms with
a common exponential upper bound.
-/

public section
namespace Papers.arxiv_2610_40510.IndepMoment

open Finset
open scoped Finset Papers.arxiv_2610_40510

variable {d n k : ℕ} {g : RegPairing d n} {z : (Fin n → Bool) × (Fin n → Bool)}

private lemma joint_count (σ : Fin n → Fin 4) (i j : Fin 4) (h : i ≠ j) :
    vertexSpinCount σ i + vertexSpinCount σ j = #(univ.filter fun v => σ v = i ∨ σ v = j) := by
  rw [filter_or, vertexSpinCount, vertexSpinCount, card_union_of_disjoint]
  exact disjoint_left.mpr fun _ hi hj => h ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

private lemma vertex_marginals (hz : z ∈ marked g k ×ˢ marked g k) :
    vertexSpinCount (encode z) 1 + vertexSpinCount (encode z) 3 = k ∧
    vertexSpinCount (encode z) 2 + vertexSpinCount (encode z) 3 = k := by
  obtain ⟨h1, h2⟩ := mem_product.mp hz
  rw [joint_count _ 1 3 (by decide), joint_count _ 2 3 (by decide)]
  constructor
  · refine Eq.trans (congrArg Finset.card (filter_congr fun v _ => ?_)) (mem_marked.mp h1).1
    unfold encode
    cases z.1 v <;> cases z.2 v <;> decide
  · refine Eq.trans (congrArg Finset.card (filter_congr fun v _ => ?_)) (mem_marked.mp h2).1
    unfold encode
    cases z.1 v <;> cases z.2 v <;> decide

private lemma pair_law_eq (hz : z ∈ marked g k ×ˢ marked g k)
    (hs : ∑ i, profileVertexDensity n 4 (vertexSpinCount (encode z)) i = 1) :
    let χ := profileVertexDensity n 4 (vertexSpinCount (encode z))
    χ = pairLaw ((k : ℝ) / n) (χ 3) := by
  intro χ
  have ⟨h1, h2⟩ := vertex_marginals hz
  have h3 : χ 1 + χ 3 = (k : ℝ) / n := by
    simp only [χ, profileVertexDensity, ← add_div, ← Nat.cast_add, h1]
  have h4 : χ 2 + χ 3 = (k : ℝ) / n := by
    simp only [χ, profileVertexDensity, ← add_div, ← Nat.cast_add, h2]
  change ∑ i, χ i = 1 at hs
  simp [Fin.sum_univ_succ] at hs
  funext i
  fin_cases i <;> simp [pairLaw] <;> linarith

/-- Empirical profiles whose entropic rate is at most `R`. -/
@[expose] noncomputable def capped (d n : ℕ) (R : ℝ) :=
  (feasibleProfilesFinset n d 4).filter fun p =>
    profileEntropicRate d (profileVertexDensity n 4 p.1) (profileEdgeDensity n d 4 p.2) ≤ R

lemma pair_mem_capped (hd : 1 ≤ d) (hn : 1 ≤ n) (hg : SimpleGraph.IsPairing g)
    (hx : Suitable d ((k : ℝ) / n)) (hz : z ∈ marked g k ×ˢ marked g k) :
    spinProfile (encode z) g ∈ capped d n (2 * rate d ((k : ℝ) / n)) := by
  have hm := spinProfile_mem_feasibleProfilesFinset (encode z) hg
  have hQ := isEdgeMarginal_of_isFeasibleProfile hd hn (mem_feasibleProfilesFinset.mp hm)
  have hχ : profileVertexDensity n 4 (spinProfile (encode z) g).1 =
      pairLaw ((k : ℝ) / n) (profileVertexDensity n 4 (spinProfile (encode z) g).1 3) :=
    pair_law_eq hz hQ.2.1
  refine mem_filter.mpr ⟨hm, ?_⟩
  rw [hχ] at hQ ⊢
  refine pair_rate hx hQ ?_
  intro i j he
  refine marked_allowed hz (i := i) (j := j) ?_
  rw [profileEdgeDensity] at he
  rw [lt_div_iff₀ (by positivity), zero_mul] at he
  exact Nat.cast_pos.mp he

lemma square_le_fibers (hd : 1 ≤ d) (hn : 1 ≤ n) (hg : SimpleGraph.IsPairing g)
    (hx : Suitable d ((k : ℝ) / n)) :
    (#(marked g k) : ℝ) ^ 2 ≤
      ∑ p ∈ capped d n (2 * rate d ((k : ℝ) / n)), (#(fiber g p) : ℝ) := by
  let s := marked g k ×ˢ marked g k
  let t := capped d n (2 * rate d ((k : ℝ) / n))
  have hm : ∀ z ∈ s, spinProfile (encode z) g ∈ t :=
    fun _ hz => pair_mem_capped hd hn hg hx hz
  have h : #s ≤ ∑ p ∈ t, #(fiber g p) := by
    rw [card_eq_sum_card_fiberwise hm]
    refine sum_le_sum fun p _ => card_le_card_of_injOn encode ?_ (encode_injective n).injOn
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
  rw [show #s = #(marked g k) ^ 2 by rw [sq]; exact card_product _ _] at h
  exact_mod_cast h

end Papers.arxiv_2610_40510.IndepMoment
