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

public import Papers.arxiv_2611_05981.ExploreBranch
public import Papers.arxiv_2611_05981.RowChildren
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform finite-depth exploration of the planted formula
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

noncomputable section

open Finset Augmentation ForwardForcing

open Filter

variable {n k m b j J r : ℕ} {hkn : k ≤ n} {z : Assignment n} {v : Fin n}
  {B W : Finset (Fin n)} {A E : RowEvent n k} {δ ε : ℝ} {T : Trial}
  {p : Option ℕ → ℝ}

/-- A clean row reserves disjoint blocks of fresh variables. The budget and
error add over the explorations starting at these variables. -/
theorem descend_children {u w : ℝ} (ht : Moments T u w) (he : 0 ≤ ε) (hj : j ≤ J)
    (hc : ((J * (k - 1) : ℕ) : ℝ) * ε ≤ δ)
    (d : Fin j → RowClause k z v) (hd : RowClean z v (insert v B ∪ W) d)
    (ih : ∀ B' W' : Finset (Fin n),
      B'.card + W'.card ≤ (insert v B).card + W.card + J * (k - 1) * (b + 1) →
      ∀ u, u ∉ B' ∪ W' → Simulates hkn m z B' W' T (rootW r z u) b ε) :
    Descend hkn m z v B W (r + 1) (choices T (k - 1)) (J * (k - 1) * b) δ d := by
  have hle := Nat.mul_le_mul_right (k - 1) hj
  have hs := sim_children (B := insert v B) (W := W) (b := b) (r := r) (hkn := hkn)
    (m := m) (z := z) ht he (fun i ↦ rowPartners (d i)) (fun i ↦ rowPartners_card (d i))
    (fun _ _ h ↦ hd.2 _ _ h) hd.1 (fun B' W' h ↦ ih B' W'
      (h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _)))
  exact ⟨_, _, _, Nat.mul_le_mul_right _ hle,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) he).trans hc, hs,
    fun _ _ _ hn hr hx ↦ rootW_join d hr hn hx⟩

private theorem exists_cut (M : ℝ) (hd : 0 < δ) : ∃ J : ℕ, M ≤ δ * (J + 1) := by
  obtain ⟨J, hj⟩ := exists_nat_gt (M / δ)
  exact ⟨J, by linarith [(div_lt_iff₀ hd).mp hj]⟩

/-- For fixed depth and a bounded forcing mean, any fixed error tolerance
admits a uniform exploration budget. The budget is independent of both n
and the number of previously exposed or reserved labels. -/
theorem eventual_explore (hk : 2 ≤ k) (M : ℝ) (r : ℕ) (he : 0 < ε) :
    ∃ b : ℕ, ∀ L : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m : ℕ),
      forcingMean n k m ≤ M → ∀ (z : Assignment n) (B W : Finset (Fin n)),
        B.card + W.card ≤ L → ∀ v, v ∉ B ∪ W →
          Simulates hkn m z B W (tree k (forcingMean n k m) r) (rootW r z v) b ε := by
  induction r generalizing ε with
  | zero =>
    have hd : 0 < ε / 3 := by positivity
    obtain ⟨J, hJ⟩ := exists_cut M hd
    refine ⟨1, fun L ↦ ?_⟩
    filter_upwards [eventual_rowClean hk J (L + 1) hd] with n hf
    intro hkn m hm z B W hL v hv
    have hw : (insert v B ∪ W).card ≤ L + 1 := by
      have := card_insert_le v B
      have := card_union_le (insert v B) W
      omega
    rw [tree]
    exact sim_branch (b := 0) hk (trivial_failure 0) hd.le hv (fun j hj ↦ hf z v _ j hw hj)
      (hm.trans hJ) (by linarith) (fun _ _ d _ ↦ descend_zero hd.le d)
  | succ r ih =>
    have hd : 0 < ε / 3 := by positivity
    obtain ⟨J, hJ⟩ := exists_cut M hd
    let N := J * (k - 1)
    let α := ε / 3 / ((N : ℝ) + 1)
    have ha : 0 < α := by unfold α; positivity
    have hc : (N : ℝ) * α ≤ ε / 3 := by
      unfold α
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    obtain ⟨b, hi⟩ := ih ha
    refine ⟨N * b + 1, fun L ↦ ?_⟩
    filter_upwards [eventual_rowClean hk J (L + 1) hd, hi (L + 1 + N * (b + 1))] with n hf hs
    intro hkn m hm z B W hL v hv
    have hw : (insert v B).card + W.card ≤ L + 1 := by
      have := card_insert_le v B
      omega
    have ht := tree_moments k (show 0 ≤ forcingMean n k m by unfold forcingMean; positivity) r
    rw [tree]
    refine sim_branch hk (ht.choices (k - 1)) hd.le hv
      (fun j hj ↦ hf z v _ j ((card_union_le _ _).trans hw) hj) (hm.trans hJ)
      (by linarith) ?_
    intro j hj d h
    exact descend_children ht ha.le hj hc d h fun B' W' h' ↦
      hs hkn m hm z B' W' (h'.trans (Nat.add_le_add_right hw _))

end

end

end Papers.arxiv_2611_05981.LocalRepair
