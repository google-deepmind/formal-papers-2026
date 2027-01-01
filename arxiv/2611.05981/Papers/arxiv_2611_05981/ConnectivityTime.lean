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

public import Papers.arxiv_2611_05981.ConnectivityBits
public import Papers.arxiv_2611_05981.TimeProgram

/-!
# Algorithmic single-variable connectivity
-/

namespace Papers.arxiv_2611_05981.Connectivity

public section

noncomputable section

open Filter Finset Augmentation ConnectEvents LocalRepair

open FairBits

variable {n k m limit b T D : ℕ}

/-- Direct success fraction of the finite program on uniformly random strings. -/
@[expose] def machineChance (p : Time.Program) (limit b T : ℕ)
    (d : FormulaDraw n k m) (σ τ : Assignment n) : ℝ :=
  (#{u : Block (bits n k m (T * n)) |
    (p.run (Time.encode limit b T d σ τ u)).value ≠ Time.code (none : Option (List (Fin n)))}
      : ℝ) / 2 ^ bits n k m (T * n)

theorem machineChance_eq {p : Time.Program} (hp : Time.Implements p D) (hn : 0 < n)
    (hk : k ≤ n) (limit b T : ℕ) (d : FormulaDraw n k m) (σ τ : Assignment n) :
    machineChance p limit b T d σ τ = chance hn hk limit b T d σ τ := by
  unfold machineChance chance
  congr 3
  ext u
  simp only [mem_filter, (hp hn hk limit b T d σ τ u).1, ne_eq, (Time.output_inj n).eq_iff]
  cases solve hn hk limit b T d σ τ u <;> simp

/-- All control branches, including unsuccessful runs and the empty formula. -/
theorem machine_run {p : Time.Program} (hp : Time.Implements p D)
    (hn : 0 < n) (hk : k ≤ n) (limit b T : ℕ) (d : FormulaDraw n k m) (σ τ : Assignment n)
    (u : Block (bits n k m (T * n))) :
    let out := p.run (Time.encode limit b T d σ τ u)
    out.ticks ≤ Time.factor k limit b T ^ D * (n + m + 1) ^ D ∧
      (out.value = Time.code (none : Option (List (Fin n))) ∨
        ∃ w, out.value = Time.code (some w) ∧ SatisfyingPath (drawFormula d) univ σ τ w ∧
          w.length ≤ budget n m T b) := by
  obtain ⟨h, ht⟩ := hp hn hk limit b T d σ τ u
  refine ⟨ht, ?_⟩
  cases he : solve hn hk limit b T d σ τ u with
  | none => exact Or.inl (h.trans (congrArg Time.code he))
  | some w => exact Or.inr ⟨w, h.trans (congrArg Time.code he), solve_correct he⟩

theorem linear_budget (n m T b : ℕ) : budget n m T b ≤ (1 + 2 * T + 2 * b) * n := by
  unfold budget
  split
  · exact Nat.le_mul_of_pos_left _ (by omega)
  · exact Nat.mul_le_mul_right _ (by omega)

open scoped Classical in
/-- Theorem 1.1. One program and an absolute time exponent. For each sufficiently
large width we fix the integer loop parameters once. Every output is checked, and
the same high-probability event gives success and the intrinsic giant diameter. -/
theorem algorithmic_connectivity :
    ∃ (p : Time.Program) (D : ℕ), Time.Implements p D ∧
      ∀ᶠ k : ℕ in atTop, ∃ T b : ℕ, 0 < T ∧ 0 < b ∧
        ∀ᶠ n : ℕ in atTop, ∃ (_hn : 0 < n) (hk : k ≤ n), ∀ m : ℕ, (m : ℝ) / n ≤ endpoint k →
          bits n k m (T * n) ≤ 2 * (1 + T) * (7 + 3 * T) * (n + m + 1) ^ 4 ∧
          budget n m T b ≤ (1 + 2 * T + 2 * b) * n ∧
          (∀ (d : FormulaDraw n k m) (σ τ : Assignment n) (u : Block (bits n k m (T * n))),
            let out := p.run (Time.encode (cutoff k) b T d σ τ u)
            out.ticks ≤ Time.factor k (cutoff k) b T ^ D * (n + m + 1) ^ D ∧
              (out.value = Time.code (none : Option (List (Fin n))) ∨
                ∃ w, out.value = Time.code (some w) ∧ SatisfyingPath (drawFormula d) univ σ τ w ∧
                  w.length ≤ budget n m T b)) ∧
          1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with
            Typical (drawFormula d) (machineChance p (cutoff k) b T d) (budget n m T b),
              drawMass hk d := by
  obtain ⟨p, D, hp⟩ := Time.solver_program
  refine ⟨p, D, hp, ?_⟩
  filter_upwards [eventual_fair] with k h
  obtain ⟨T, b, hT, hb, hh⟩ := h
  refine ⟨T, b, hT, hb, ?_⟩
  filter_upwards [hh] with n hw
  obtain ⟨hn, hk, he⟩ := hw
  refine ⟨hn, hk, fun m hm ↦
    ⟨bits_le hk m T, linear_budget .., machine_run hp hn hk _ _ _, ?_⟩⟩
  have eq : machineChance p (n := n) (k := k) (m := m) (cutoff k) b T =
      chance hn hk (cutoff k) b T :=
    funext fun d ↦ funext fun σ ↦ funext fun τ ↦ machineChance_eq hp hn hk _ _ _ d σ τ
  rw [eq]
  exact he m hm

end

end

end Papers.arxiv_2611_05981.Connectivity
