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

public import Papers.arxiv_2611_05981.ForcingDriftSize
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-success selection in a forward forcing tree

An outcome records all sampled branches, even those unused by the selected
tree. Its output is either failure or a count of selected variables.
Independent products model the ordered children of a clause and the
collection of all clauses forcing a parent.
-/

namespace Papers.arxiv_2611_05981.ForwardForcing

public section

noncomputable section

open Filter Real ForcingDrift

/-- Countable sample space, point masses and the result of a selection.
A failed selection has no size. -/
structure Trial where
  /-- Full outcomes, including unselected branches. -/
  Sample : Type
  [countable : Countable Sample]
  /-- Probability of the outcome. -/
  mass : Sample → ℝ
  /-- Optional size returned by the selection rule. -/
  select : Sample → Option ℕ

attribute [instance] Trial.countable

/-- Indicator of a successful selection. -/
@[expose] def hit : Option ℕ → ℝ
  | none => 0
  | some _ => 1

/-- Count only selected variables in successful outcomes. -/
@[expose] def cost : Option ℕ → ℝ
  | none => 0
  | some j => j

/-- A normalized nonnegative mass function with success probability `p`
and size moment `p * W`. The latter avoids division at zero probability. -/
structure Moments (T : Trial) (p W : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ T.mass x
  total : HasSum T.mass 1
  success : HasSum (fun x ↦ T.mass x * hit (T.select x)) p
  size : HasSum (fun x ↦ T.mass x * cost (T.select x)) (p * W)

/-- The empty list of alternatives fails, whereas the empty list of
required branches succeeds with no selected children. -/
@[expose] def trivialTrial (a : Option ℕ) : Trial :=
  ⟨Unit, fun _ ↦ 1, fun _ ↦ a⟩

/-- Draw both ordered inputs independently before combining their outputs. -/
@[expose] def pair (S T : Trial) (f : Option ℕ → Option ℕ → Option ℕ) : Trial :=
  ⟨S.Sample × T.Sample, fun x ↦ S.mass x.1 * T.mass x.2,
    fun x ↦ f (S.select x.1) (T.select x.2)⟩

/-- A clause chooses the first child admitting a complete tree. -/
@[expose] def choices (T : Trial) : ℕ → Trial
  | 0 => trivialTrial none
  | d + 1 => pair T (choices T d) Option.or

/-- A variable needs a successful choice in every forcing clause.
This count does not yet include the parent variable itself. -/
@[expose] def required (T : Trial) : ℕ → Trial
  | 0 => trivialTrial (some 0)
  | j + 1 => pair T (required T j) (Option.map₂ (· + ·))

variable {S T : Trial} {p q W V : ℝ}

private theorem product_sum {A B : Type} {f : A → ℝ} {g : B → ℝ} {s t : ℝ}
    (hf : HasSum f s) (hg : HasSum g t) :
    HasSum (fun x : A × B ↦ f x.1 * g x.2) (s * t) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

private theorem product_total (hS : Moments S p W) (hT : Moments T q V)
    (f : Option ℕ → Option ℕ → Option ℕ) : HasSum (pair S T f).mass 1 := by
  simpa only [one_mul, pair] using product_sum hS.total hT.total

private theorem Moments.first (hS : Moments S p W) (hT : Moments T q W) :
    Moments (pair S T Option.or) (p + (1 - p) * q) W := by
  refine ⟨fun x ↦ mul_nonneg (hS.nonneg x.1) (hT.nonneg x.2), product_total hS hT _, ?_, ?_⟩
  · have ht := (product_sum hS.success hT.total).add
      (product_sum (hS.total.sub hS.success) hT.success)
    rw [mul_one] at ht
    refine ht.congr_fun fun x ↦ ?_
    simp only [pair]
    cases S.select x.1 <;> cases T.select x.2 <;> simp [hit]
  · have ht := (product_sum hS.size hT.total).add
      (product_sum (hS.total.sub hS.success) hT.size)
    rw [mul_one, ← mul_assoc (1 - p), ← add_mul] at ht
    refine ht.congr_fun fun x ↦ ?_
    simp only [pair]
    cases S.select x.1 <;> cases T.select x.2 <;>
      simp [hit, cost, mul_assoc, mul_comm, mul_left_comm]

private theorem Moments.both (hS : Moments S p W) (hT : Moments T q V) :
    Moments (pair S T (Option.map₂ (· + ·))) (p * q) (W + V) := by
  refine ⟨fun x ↦ mul_nonneg (hS.nonneg x.1) (hT.nonneg x.2), product_total hS hT _, ?_, ?_⟩
  · refine (product_sum hS.success hT.success).congr_fun fun x ↦ ?_
    simp only [pair]
    cases S.select x.1 <;> cases T.select x.2 <;> simp [hit, Option.map₂]
  · have ht := (product_sum hS.size hT.success).add (product_sum hS.success hT.size)
    rw [show p * W * q + p * (q * V) = p * q * (W + V) by ring] at ht
    refine ht.congr_fun fun x ↦ ?_
    simp only [pair]
    cases S.select x.1 <;> cases T.select x.2 <;> simp [hit, cost, Option.map₂]
    ring

theorem trivial_failure (W : ℝ) : Moments (trivialTrial none) 0 W := by
  unfold trivialTrial
  constructor
  · exact fun _ ↦ zero_le_one
  all_goals
    convert hasSum_fintype (β := Unit) _ using 1
    simp [hit, cost]

private theorem trivial_success : Moments (trivialTrial (some 0)) 1 0 := by
  unfold trivialTrial
  constructor
  · exact fun _ ↦ zero_le_one
  all_goals
    convert hasSum_fintype (β := Unit) _ using 1
    simp [hit, cost]

/-- The selected child has the same conditional size moment as an
individual successful child, regardless of the number of alternatives. -/
theorem Moments.choices (h : Moments T p W) (d : ℕ) :
    Moments (choices T d) (1 - (1 - p) ^ d) W := by
  induction d with
  | zero => rw [ForwardForcing.choices, pow_zero, sub_self]; exact trivial_failure _
  | succ d ih =>
    rw [ForwardForcing.choices, pow_succ, show 1 - (1 - p) ^ d * (1 - p) =
      p + (1 - p) * (1 - (1 - p) ^ d) by ring]
    exact h.first ih

/-- Conditional on success at every forcing clause, the sizes add. -/
theorem Moments.required (h : Moments T p W) (j : ℕ) :
    Moments (required T j) (p ^ j) (j * W) := by
  induction j with
  | zero =>
    rw [ForwardForcing.required, pow_zero, Nat.cast_zero, zero_mul]
    exact trivial_success
  | succ j ih =>
    rw [ForwardForcing.required, pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm]
    exact h.both ih

end

end

end Papers.arxiv_2611_05981.ForwardForcing
