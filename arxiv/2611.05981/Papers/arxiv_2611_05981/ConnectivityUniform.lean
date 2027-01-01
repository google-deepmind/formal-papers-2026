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

public import Papers.arxiv_2611_05981.ConnectivityTime
public import Papers.arxiv_2611_05981.TimeAbsolute
public import Papers.arxiv_2611_05981.TimePrefix

/-!
# Single-variable connectivity with no width-dependent advice
-/

namespace Papers.arxiv_2611_05981.Connectivity

public section

noncomputable section

open Filter Finset Augmentation ConnectEvents LocalRepair

open FairBits

variable {n k m D : ℕ}

theorem uniform_correct {p : Time.Program} (hp : Time.Uniform p D)
    (hn : 0 < n) (hk : k ≤ n) (d : FormulaDraw n k m) (σ τ : Assignment n)
    (u : Block (bits n k m (n * n))) :
    let out := p.run (Time.rawInput d σ τ u)
    out.ticks ≤ (n + m + 1) ^ D ∧
      (out.value = Time.code (none : Option (List (Fin n))) ∨
        ∃ w, out.value = Time.code (some w) ∧ SatisfyingPath (drawFormula d) univ σ τ w) := by
  obtain ⟨h, ht⟩ := hp hn hk d σ τ u
  refine ⟨ht, ?_⟩
  cases he : Time.tune hn hk d σ τ u with
  | none => exact Or.inl (h.trans (congrArg Time.code he))
  | some w => exact Or.inr ⟨w, h.trans (congrArg Time.code he), Time.tune_correct he⟩

open scoped Classical in
/-- A uniform version of Theorem 1.1. Only n, k, m, the original clauses,
two endpoints and independent bits are given to the program. The success
event requires the returned path to have linear length. The constants in
that length bound are chosen for the analysis only. -/
theorem uniform_connectivity :
    ∃ (p : Time.Program) (D : ℕ), Time.Uniform p D ∧
      (∀ {n k m : ℕ} (_hn : 0 < n) (_hk : k ≤ n) (d : FormulaDraw n k m)
        (σ τ : Assignment n) (u : Block (bits n k m (n * n))),
        let out := p.run (Time.rawInput d σ τ u)
        bits n k m (n * n) ≤ (n + m + 1) ^ 10 ∧
        out.ticks ≤ (n + m + 1) ^ D ∧
        (out.value = Time.code (none : Option (List (Fin n))) ∨
          ∃ w, out.value = Time.code (some w) ∧ SatisfyingPath (drawFormula d) univ σ τ w)) ∧
      ∀ᶠ k : ℕ in atTop, ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∃ (hn : 0 < n) (hk : k ≤ n),
        ∀ m : ℕ, (m : ℝ) / n ≤ endpoint k → ∃ L ≤ C * n,
          1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with
            Typical (drawFormula d) (Time.shortRate hn hk L d) L, drawMass hk d := by
  obtain ⟨p, D, hp⟩ := Time.uniform_program
  refine ⟨p, D, hp, ?_, ?_⟩
  · intro n k m hn hk d σ τ u
    exact ⟨Time.uniform_bits hn hk m, uniform_correct hp hn hk d σ τ u⟩
  filter_upwards [eventual_fair] with k h
  obtain ⟨T, b, _, _, hh⟩ := h
  refine ⟨1 + 2 * T + 2 * b, ?_⟩
  filter_upwards [hh, eventually_ge_atTop T, eventually_ge_atTop b,
    eventually_ge_atTop (cutoff k), eventually_ge_atTop ((k + 1) ^ cutoff k)] with
      n hw ht hb hr hc
  obtain ⟨hn, hk, he⟩ := hw
  refine ⟨hn, hk, fun m hm ↦
    ⟨budget n m T b, linear_budget .., (he m hm).trans ?_⟩⟩
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ ↦ (drawMass_pos hk d).le)
  intro d hd
  obtain ⟨hu, htyp⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hu, htyp.mono fun σ _ τ _ ↦
    Time.tune_dominates hn hk hr hb ht hc d σ τ⟩

end

end

end Papers.arxiv_2611_05981.Connectivity
