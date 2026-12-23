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

public import Papers.arxiv_2611_05981.TreeFlowGain
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-!
# Splitting the root experiment into an ordered tree and its tape
-/

namespace Papers.arxiv_2611_05981.TreeFlow

public section

noncomputable section

open Real SoftField Finset

variable {d r : ℕ} {S : Finset (Shape d)} {θ μ : ℝ}

/-- A tree with an exposed first row and no retention bits. -/
abbrev Plain (S : Finset (Shape d)) (r : ℕ) := Cloud (ClauseSample S (Tree S r))

/-- One bit for each child of each root clause. -/
abbrev Tape (w : Plain S r) := Fin w.1 → Fin d → Bool

/-- Pair the bit at each position with its child subtree. -/
@[expose] def attach (w : Plain S r) (b : Tape w) : Root S r :=
  ⟨w.1, fun j ↦ (fun i ↦ (b j i, (w.2 j).1 i), (w.2 j).2)⟩

/-- Exact change of variables, including repeated identical child trees. -/
@[expose] def attachEquiv (S : Finset (Shape d)) (r : ℕ) :
    (Σ w : Plain S r, Tape w) ≃ Root S r where
  toFun p := attach p.1 p.2
  invFun w :=
    ⟨⟨w.1, fun j ↦ (fun i ↦ ((w.2 j).1 i).2, (w.2 j).2)⟩, fun j i ↦ ((w.2 j).1 i).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Mass of a particular tape, for the fixed ordered tree. -/
@[expose] def tapeMass (θ : ℝ) {w : Plain S r} (b : Tape w) :=
  ∏ j, ∏ i, bit θ (b j i)

theorem tape_nonneg (ht : θ ∈ Set.Icc (0 : ℝ) 1) {w : Plain S r} (b : Tape w) :
    0 ≤ tapeMass θ b :=
  prod_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ bit_nonneg ht _

theorem tape_total (θ : ℝ) (w : Plain S r) : ∑ b : Tape w, tapeMass θ b = 1 := by
  rw [← tsum_fintype (L := SummationFilter.unconditional (Tape w)) (tapeMass θ (w := w))]
  exact (tuples w.1 (tuples d (bit_sum θ))).tsum_eq

theorem row_sum {A : Type} {p : A → ℝ} (hp : HasSum p 1) (S : Finset (Shape d)) (μ : ℝ) :
    HasSum (row S μ p) (S.card * μ) := by
  have h := tuples d hp
  have ht : HasSum (fun _ : ↥S ↦ μ) (S.card * μ) := by
    simpa using hasSum_fintype (fun _ : ↥S ↦ μ)
  have hm := h.mul ht (summable_mul_of_summable_norm h.summable.norm ht.summable.norm)
  rw [one_mul] at hm
  exact hm

theorem row_nonneg {A : Type} {p : A → ℝ} (hp : ∀ i, 0 ≤ p i)
    (S : Finset (Shape d)) (hu : 0 ≤ μ) (i) : 0 ≤ row S μ p i :=
  mul_nonneg (prod_nonneg fun _ _ ↦ hp _) hu

theorem mass_nonneg (S : Finset (Shape d)) (hu : 0 ≤ μ) (r) :
    ∀ x, 0 ≤ mass S μ r x := by
  induction r with
  | zero => exact fun _ ↦ zero_le_one
  | succ r ih => exact weight_nonneg (row_nonneg ih S hu)

theorem mass_sum (S : Finset (Shape d)) (hu : 0 ≤ μ) (r) : HasSum (mass S μ r) 1 := by
  induction r with
  | zero => change HasSum (fun _ : Unit ↦ (1 : ℝ)) 1; simp
  | succ r ih =>
    exact weight_total (row_nonneg (mass_nonneg S hu r) S hu) (row_sum ih S μ).summable

theorem retained_sum {A : Type} {p : A → ℝ} (hp : HasSum p 1) (θ : ℝ) :
    HasSum (retained θ p) 1 := by
  have he := (bit_sum θ).mul hp (summable_mul_of_summable_norm
    (bit_sum θ).summable.norm hp.summable.norm)
  rw [one_mul] at he
  exact he

theorem attach_mass (hu : 0 ≤ μ) (θ : ℝ) (w : Plain S r) (b : Tape w) :
    rootMass S μ θ r (attach w b) = mass S μ (r + 1) w * tapeMass θ b := by
  have hp := mass_sum S hu r
  rw [rootMass, mass, weight, weight, (row_sum hp S μ).tsum_eq,
    (row_sum (retained_sum hp θ) S μ).tsum_eq]
  simp only [attach, row, retained, tapeMass, prod_mul_distrib]
  let C := exp (-((S.card : ℝ) * μ)) / w.1.factorial
  let B := ∏ j, ∏ i, bit θ (b j i)
  let Y := ∏ j, ∏ i, mass S μ r ((w.2 j).1 i)
  let Z := ∏ _ : Fin w.1, μ
  change C * (B * Y * Z) = C * (Y * Z) * B
  ring

end

end

end Papers.arxiv_2611_05981.TreeFlow
