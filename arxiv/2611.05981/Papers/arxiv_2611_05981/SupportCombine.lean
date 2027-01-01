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

public import Papers.arxiv_2611_05981.SupportSplit
import Mathlib.Tactic.Ring

/-!
# The observed partner lists have the marked Poisson law
-/

namespace Papers.arxiv_2611_05981.PoissonSupport

public section

noncomputable section

open Real Finset MeasureTheory ProbabilityTheory SoftField
open scoped NNReal ENNReal

variable {n d : ℕ} {v : Fin n} {a : ℝ≥0} {h : d + 1 ≤ n}
variable {M : Type} [AddCommMonoid M] {U V : Finset (Fin n)}
variable {r : Rows n d} {y : Label n d → M}

open scoped Classical in
/-- The zero-one payoff of a property. -/
@[expose] def hit (P : M → Prop) (x : M) : ℝ := if P x then 1 else 0

omit [AddCommMonoid M] in
theorem hit_probe (P : M → Prop) : Probe (hit P) :=
  ⟨fun _ ↦ by unfold hit; split <;> simp,
    1, fun _ ↦ by unfold hit; split <;> simp⟩

/-- Test a sum over U together with specified values of the rows in V. -/
@[expose] def slice (y : Label n d → M) (P : M → Prop) (t : M)
    (U V : Finset (Fin n)) (r : Rows n d) : Set (Sample n d) :=
  {ω | ω ∈ cylinder V r ∧ P (t + collect y U (rows ω))}

theorem slice_meas (P : M → Prop) (t : M) :
    MeasurableSet (slice y P t U V r) :=
  (cylinder_meas _ _).inter (cylinder_event fun x ↦ P (t + collect y U x))

theorem slice_step (h : d + 1 ≤ n) (a : ℝ≥0) (P : M → Prop) (t : M)
    (hu : v ∉ U) (hv : v ∉ V) :
    (law h a).real (slice y P t (insert v U) V r) =
      ∑' x, (law h a).real (slice y P (t + shift (fun s ↦ y ⟨v, s⟩) x) U
        (insert v V) (Function.update r v x)) := by
  let X (x : Cloud (Partners d v)) :=
    slice y P (t + shift (fun s ↦ y ⟨v, s⟩) x) U (insert v V) (Function.update r v x)
  have hx (ω : Sample n d) (x : Cloud (Partners d v)) :
      ω ∈ X x ↔ rows ω v = x ∧ ω ∈ slice y P t (insert v U) V r := by
    simp only [X, slice, Set.mem_ofPred_eq, cylinder_insert hv, collect_insert hu, and_assoc]
    exact and_congr_right fun he ↦ by rw [he, add_assoc]
  have he : slice y P t (insert v U) V r = ⋃ x, X x := by
    ext ω
    simp only [Set.mem_iUnion, hx]
    exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  rw [he]
  apply real_partition h a X (fun _ ↦ slice_meas ..)
  intro x x' hne
  exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne
    (((hx ω x).mp h₁).1.symm.trans ((hx ω x').mp h₂).1)

theorem slice_mass (h : d + 1 ≤ n) (a : ℝ≥0) (y : Label n d → M)
    (P : M → Prop) (t : M) (hd : Disjoint U V) (r : Rows n d) :
    (law h a).real (slice y P t U V r) = mass a V r * average a U y (hit P) t := by
  classical
  induction U using Finset.induction_on generalizing V r t with
  | empty =>
    rw [average_empty a y (hit_probe P)]
    by_cases hp : P t
    · have he : slice y P t ∅ V r = cylinder V r := by ext; simp [slice, collect, hp]
      rw [he, cylinder_mass, hit, ite_eq_left hp, mul_one]
    · have he : slice y P t ∅ V r = ∅ := by ext; simp [slice, collect, hp]
      rw [he, measureReal_empty, hit, ite_eq_right hp, mul_zero]
  | @insert v U hu ih =>
    obtain ⟨hv, hd'⟩ := disjoint_insert_left.mp hd
    have hU := disjoint_insert_right.mpr ⟨hu, hd'⟩
    rw [slice_step h a P t hu hv, average_insert a hu y (hit_probe P), ← tsum_mul_left]
    refine tsum_congr fun x ↦ ?_
    rw [ih _ hU, mass_insert hv]
    ring

theorem law_collect (h : d + 1 ≤ n) (a : ℝ≥0) (y : Label n d → M) (P : M → Prop) :
    (law h a).real {ω | P (collect y univ (rows ω))} = average a univ y (hit P) 0 := by
  let r : Rows n d := fun _ ↦ ⟨0, Fin.elim0⟩
  have hh := slice_mass h a y P 0 (U := univ) (V := ∅) (disjoint_empty_right _) r
  simpa [slice, cylinder, mass] using hh

end

end

end Papers.arxiv_2611_05981.PoissonSupport
