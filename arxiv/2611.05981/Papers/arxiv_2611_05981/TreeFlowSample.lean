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

public import Papers.arxiv_2611_05981.TreeFlowStep

/-!
# Ordered finite-depth planted trees and their reveal messages
-/

namespace Papers.arxiv_2611_05981.TreeFlow

public section

noncomputable section

open Real SoftField Finset

variable {d r : ℕ} {S : Finset (Shape d)}

/-- A labelled-by-position tree of depth at most r. Each interior
vertex has an ordered list of clauses and d children per clause. -/
@[expose] def Tree (S : Finset (Shape d)) : ℕ → Type
  | 0 => Unit
  | r + 1 => Cloud (ClauseSample S (Tree S r))

/-- At the root the child positions carry additional retention bits. -/
abbrev Root (S : Finset (Shape d)) (r : ℕ) :=
  Cloud (ClauseSample S (Bool × Tree S r))

instance treeCountable (S : Finset (Shape d)) (r : ℕ) : Countable (Tree S r) := by
  induction r with
  | zero => rw [Tree]; infer_instance
  | succ r ih => rw [Tree]; infer_instance

/-- Clause intensity, written without restricting the rate to positive values. -/
@[expose] def row {A : Type} (S : Finset (Shape d)) (μ : ℝ) (p : A → ℝ)
    (c : ClauseSample S A) := (∏ i, p (c.1 i)) * μ

/-- All clauses at all vertices have the same rate per sign pattern. -/
@[expose] def mass (S : Finset (Shape d)) (μ : ℝ) : (r : ℕ) → Tree S r → ℝ
  | 0 => fun _ ↦ 1
  | r + 1 => weight (row S μ (mass S μ r))

/-- Joint mass of the tree and the depth-one bits. -/
@[expose] def rootMass (S : Finset (Shape d)) (μ θ : ℝ) (r : ℕ) : Root S r → ℝ :=
  weight (row S μ (retained θ (mass S μ r)))

/-- The boundary is pinned, even when it consists of an isolated vertex. -/
@[expose] def message (S : Finset (Shape d)) (T : ℝ) : (r : ℕ) → Tree S r → Message
  | 0 => fun _ ↦ none
  | r + 1 => combine T (contribution S (message S T r))

/-- At depth one failed bits freeze the whole child subtree. -/
@[expose] def rootMessage (S : Finset (Shape d)) (T : ℝ) (r : ℕ) : Root S r → Message :=
  combine T (contribution S (keep (message S T r)))

variable {P : Params} {U : Finset (Shape P.d)} {θ : ℝ}

theorem Admissible.messages (h : Admissible U) (r : ℕ) :
    Represents P (mass U P.rate r) (message U P.T r) (P.marked r) := by
  induction r with
  | zero => exact boundary_represents P
  | succ r ih => exact ih.step h

theorem Admissible.root (h : Admissible U) (ht : θ ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) :
    Represents P (rootMass U P.rate θ r) (rootMessage U P.T r) (P.output r θ) :=
  ((h.messages (P := P) r).retain ht).step h

/-- The free root is resampled against its planted bit. Normalize its
flip probability by the unrevealed volume. -/
@[expose] def reward (z : Mark) := q (-z.1) / z.2

theorem reward_unit (z : Mark) : reward z ∈ Set.Icc (0 : ℝ) 1 := by
  have hp := q_pos (-z.1)
  refine ⟨div_nonneg hp.le (Nat.cast_nonneg _), ?_⟩
  by_cases he : z.2 = 0
  · simp [reward, he]
  have hs : (1 : ℝ) ≤ z.2 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
  exact (div_le_one (zero_lt_one.trans_le hs)).mpr ((q_lt_one _).le.trans hs)

theorem probe_reward : Probe reward :=
  ⟨fun z ↦ (reward_unit z).1, 1, fun z ↦ (reward_unit z).2⟩

theorem value_reward (X : MarkedLaw) : freeValue X reward = X.pay := by
  simp only [freeValue, reward, MarkedLaw.pay, payoff_eq, mul_assoc]

/-- Exact expectation on the finite-depth marked tree experiment. -/
theorem Admissible.prediction (h : Admissible U) (ht : θ ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) :
    HasSum (fun x ↦ rootMass U P.rate θ r x * eval reward (rootMessage U P.T r x))
      (P.predicted r θ) := by
  have he := (h.root (P := P) ht r).statistic probe_reward
  rw [value_reward] at he
  exact he

end

end

end Papers.arxiv_2611_05981.TreeFlow
