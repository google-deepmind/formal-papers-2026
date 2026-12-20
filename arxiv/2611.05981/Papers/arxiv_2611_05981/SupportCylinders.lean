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

public import Papers.arxiv_2611_05981.SupportRows

/-!
# Independence and a countable partition by one additional row
-/

namespace Papers.arxiv_2611_05981.PoissonSupport

public section

noncomputable section

open Real Finset MeasureTheory ProbabilityTheory SoftField
open scoped NNReal ENNReal

variable {n d : ℕ} {v : Fin n} {a : ℝ≥0} {h : d + 1 ≤ n}

/-- The observable rows, with repetitions and independent partner choices. -/
abbrev Rows (n d : ℕ) := (v : Fin n) → Cloud (Partners d v)

/-- Every unread suffix is ignored. -/
@[expose] def rows (ω : Sample n d) : Rows n d := fun v ↦ observed (ω v)

/-- Specify a finite set of rows while leaving the others free. -/
@[expose] def cylinder (U : Finset (Fin n)) (r : Rows n d) : Set (Sample n d) :=
  {ω | ∀ i ∈ U, rows ω i = r i}

variable {U V : Finset (Fin n)} {r : Rows n d}

theorem cylinder_eq (U : Finset (Fin n)) (r : Rows n d) :
    cylinder U r = Set.pi (↑U) (fun i ↦ {x | observed x = r i}) := rfl

theorem cylinder_meas (U : Finset (Fin n)) (r : Rows n d) :
    MeasurableSet (cylinder U r) :=
  MeasurableSet.pi U.finite_toSet.countable fun i _ ↦ observed_meas (r i)

/-- Probability of a specified finite collection of partner lists. -/
@[expose] def mass (a : ℝ≥0) (U : Finset (Fin n)) (r : Rows n d) :=
  ∏ v ∈ U, weight (rate a v) (r v)

theorem cylinder_mass (h : d + 1 ≤ n) (a : ℝ≥0) (U : Finset (Fin n)) (r : Rows n d) :
    (law h a).real (cylinder U r) = mass a U r := by
  rw [cylinder_eq, law, Measure.real, Measure.pi_pi_finset, ENNReal.toReal_prod]
  exact prod_congr rfl fun v _ ↦ observed_weight h a (r v)

theorem mass_insert (hv : v ∉ V) (y : Cloud (Partners d v)) :
    mass a (insert v V) (Function.update r v y) = weight (rate a v) y * mass a V r := by
  rw [mass, prod_insert hv, Function.update_self, mass]
  exact congrArg _ (prod_congr rfl fun i hi ↦ by
    rw [Function.update_of_ne (show i ≠ v from by rintro rfl; exact hv hi)])

theorem cylinder_insert (hv : v ∉ V) (y : Cloud (Partners d v)) (ω : Sample n d) :
    ω ∈ cylinder (insert v V) (Function.update r v y) ↔ rows ω v = y ∧ ω ∈ cylinder V r := by
  change (∀ i ∈ insert v V, rows ω i = _) ↔ _ ∧ ∀ i ∈ V, rows ω i = r i
  rw [forall_mem_insert, Function.update_self]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
  rw [Function.update_of_ne (show i ≠ v from by rintro rfl; exact hv hi)]

theorem cylinder_event (P : Rows n d → Prop) :
    MeasurableSet {ω : Sample n d | P (rows ω)} := by
  have he : {ω : Sample n d | P (rows ω)} = ⋃ r : {r : Rows n d // P r}, cylinder univ r.val := by
    ext ω
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨⟨rows ω, h⟩, fun _ _ ↦ rfl⟩
    · intro h
      obtain ⟨r, hr⟩ := Set.mem_iUnion.mp h
      have hh : rows ω = r.val := funext fun i ↦ hr i (mem_univ _)
      change P (rows ω)
      rw [hh]
      exact r.property
  rw [he]
  exact MeasurableSet.iUnion fun _ ↦ cylinder_meas _ _

theorem real_partition {A : Type} [Countable A] (h : d + 1 ≤ n) (a : ℝ≥0)
    (X : A → Set (Sample n d)) (hm : ∀ i, MeasurableSet (X i))
    (hd : Pairwise (fun i j ↦ Disjoint (X i) (X j))) :
    (law h a).real (⋃ i, X i) = ∑' i, (law h a).real (X i) := by
  simp only [Measure.real, measure_iUnion hd hm,
    ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)]

end

end

end Papers.arxiv_2611_05981.PoissonSupport
