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

public import Papers.arxiv_2611_05981.TreeUpdate
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.ProductMeasure

/-!
# Signed Poisson factor trees

Definition 2.3, with `d = k - 1`. The address of a child records both the clause
number and the position in that clause. Addresses are stored with the newest step
first. We sample a product over all potential addresses, then restrict to those
reachable from the root. The two marked models record literal truth values first.
Given the spins, conversion to signs is a bijection.
-/

namespace Papers.arxiv_2611_05981

public section

namespace PoissonTree

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

noncomputable section

/-- Variable addresses, with the root at the empty word. -/
abbrev Node (d : ℕ) := List (ℕ × Fin d)

/-- Each variable has a count and one mark per potential child clause. -/
abbrev Sample (d : ℕ) (M : Type) := Node d → ℕ × (ℕ → M)

variable {d : ℕ} {M : Type}

/-- One generation of the factor tree. -/
@[expose] def generation (ω : Sample d M) : ℕ → Finset (Node d)
  | 0 => {[]}
  | r + 1 => (generation ω r).biUnion fun v ↦
      ((range (ω v).1) ×ˢ univ).image fun p ↦ p :: v

theorem mem_generation {ω : Sample d M} {v : Node d} {j r : ℕ} {i : Fin d} :
    (j, i) :: v ∈ generation ω (r + 1) ↔ v ∈ generation ω r ∧ j < (ω v).1 := by
  simp [generation, and_assoc, and_left_comm, and_comm]

theorem generation_depth {ω : Sample d M} {v : Node d} {r : ℕ}
    (h : v ∈ generation ω r) : v.length = r := by
  induction r generalizing v with
  | zero => simpa [generation] using h
  | succ r ih =>
    cases v with
    | nil => simp [generation] at h
    | cons p v =>
      obtain ⟨j, i⟩ := p
      exact congrArg Nat.succ (ih (mem_generation.mp h).1)

/-- Variable vertices of the depth-`r` truncation. -/
@[expose] def ball (ω : Sample d M) (r : ℕ) := (range (r + 1)).biUnion (generation ω)

theorem mem_ball {ω : Sample d M} {v : Node d} {r : ℕ} :
    v ∈ ball ω r ↔ v ∈ generation ω v.length ∧ v.length ≤ r := by
  simp only [ball, mem_biUnion, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨s, hs, hv⟩
    rwa [generation_depth hv, and_iff_right hv]
  · exact fun h ↦ ⟨_, h.2, h.1⟩

/-- Variable occupying each literal position. Position zero is the parent. -/
@[expose] def scope (v : Node d) (j : ℕ) : Fin (d + 1) → Node d :=
  Fin.cons v fun i ↦ (j, i) :: v

theorem scope_injective (v : Node d) (j : ℕ) : Function.Injective (scope v j) := by
  intro i i'
  cases i using Fin.cases <;> cases i' using Fin.cases
  · simp
  · intro he
    simpa [scope] using congrArg List.length he
  · intro he
    simpa [scope] using congrArg List.length he
  · simp [scope]

/-- The indexed clauses of the depth-`r` truncation. -/
def clauses (ω : Sample d M) (r : ℕ) : Finset (Node d × ℕ) :=
  ((ball ω r).filter fun v ↦ v.length < r).biUnion fun v ↦
    (range (ω v).1).image fun j ↦ (v, j)

theorem mem_clauses {ω : Sample d M} {r j : ℕ} {v : Node d} :
    (v, j) ∈ clauses ω r ↔ v ∈ ball ω r ∧ v.length < r ∧ j < (ω v).1 := by
  simp [clauses, and_assoc]

theorem scope_subset {ω : Sample d M} {r j : ℕ} {v : Node d}
    (h : (v, j) ∈ clauses ω r) (i : Fin (d + 1)) : scope v j i ∈ ball ω r := by
  obtain ⟨hb, hr, hj⟩ := mem_clauses.mp h
  cases i using Fin.cases with
  | zero => exact hb
  | succ i =>
    change (j, i) :: v ∈ ball ω r
    rw [mem_ball, List.length_cons, mem_generation]
    exact ⟨⟨(mem_ball.mp hb).1, hj⟩, hr⟩

section Law

variable (d M) [MeasurableSpace M]

/-- Independent Poisson degrees and independent uniform marks at each address. -/
@[expose] def law (D : ℝ≥0) : Measure (Sample d M) :=
  Measure.infinitePi fun _ : Node d ↦ (poissonMeasure D).prod
    (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set M))

variable [Finite M] [Nonempty M]

instance law_probability (D : ℝ≥0) : IsProbabilityMeasure (law d M D) := by
  unfold law
  infer_instance

theorem degree_law (D : ℝ≥0) (v : Node d) :
    MeasurePreserving (fun ω : Sample d M ↦ (ω v).1) (law d M D) (poissonMeasure D) :=
  measurePreserving_fst.comp (measurePreserving_eval_infinitePi
    (fun _ : Node d ↦ (poissonMeasure D).prod
      (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set M))) v)

theorem mark_law (D : ℝ≥0) (v : Node d) (j : ℕ) :
    MeasurePreserving (fun ω : Sample d M ↦ (ω v).2 j) (law d M D)
      (uniformOn (Set.univ : Set M)) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformOn (Set.univ : Set M)) j).comp
    (measurePreserving_snd.comp (measurePreserving_eval_infinitePi
      (fun _ : Node d ↦ (poissonMeasure D).prod
        (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set M))) v))

end Law

/-- One independent fair sign per literal. -/
@[expose] def ordinary (d : ℕ) (D : ℝ≥0) := law d (Fin (d + 1) → Bool) D

/-- A subset of the literal positions, excluding the all-false truth pattern. -/
abbrev PlantedMark (d : ℕ) :=
  ↥((univ : Finset (Finset (Fin (d + 1)))).erase ∅)

theorem planted_card (d : ℕ) : Fintype.card (PlantedMark d) = 2 ^ (d + 1) - 1 := by
  simp [PlantedMark]

theorem planted_nonempty (d : ℕ) : Nonempty (PlantedMark d) :=
  ⟨⟨{0}, by simp⟩⟩

/-- Uniform spins and independently sampled nonempty truth patterns. -/
@[expose] def planted (d : ℕ) (a : ℝ≥0) :=
  (Measure.infinitePi (fun _ : Node d ↦ uniformOn (Set.univ : Set Bool))).prod
    (law d (PlantedMark d) (TreeUpdate.acceptedRate d a))

/-- One uniformly chosen true position in each clause. -/
@[expose] def one (d : ℕ) (a : ℝ≥0) := law d (Fin (d + 1)) ((d + 1 : ℝ≥0) * a)

instance prob_ordinary (d : ℕ) (D : ℝ≥0) : IsProbabilityMeasure (ordinary d D) := by
  unfold ordinary
  infer_instance

instance prob_planted (d : ℕ) (a : ℝ≥0) : IsProbabilityMeasure (planted d a) := by
  let := planted_nonempty d
  unfold planted
  infer_instance

instance prob_one (d : ℕ) (a : ℝ≥0) : IsProbabilityMeasure (one d a) := by
  unfold one
  infer_instance

/-- Realize a chosen set of true literal positions using the assignment `x`. -/
def signs (x : Node d → Bool) (v : Node d) (j : ℕ) (s : Finset (Fin (d + 1))) :
    Fin (d + 1) → Bool :=
  fun i ↦ if i ∈ s then x (scope v j i) else !x (scope v j i)

theorem signs_spec (x : Node d → Bool) (v : Node d) (j : ℕ) (s : Finset (Fin (d + 1)))
    (i : Fin (d + 1)) : x (scope v j i) = signs x v j s i ↔ i ∈ s := by
  by_cases h : i ∈ s <;> simp [signs, h]

/-- The planted marks index exactly the sign patterns satisfied by the given spins. -/
def plantedSigns (x : Node d → Bool) (v : Node d) (j : ℕ) :
    PlantedMark d ≃ {s : Fin (d + 1) → Bool // ∃ i, x (scope v j i) = s i} where
  toFun m := ⟨signs x v j m.val, by
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp m.property).1
    exact ⟨i, (signs_spec _ _ _ _ _).mpr hi⟩⟩
  invFun s := ⟨univ.filter (fun i ↦ x (scope v j i) = s.val i), by
    obtain ⟨i, hi⟩ := s.property
    exact mem_erase.mpr ⟨nonempty_iff_ne_empty.mp
      ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩, mem_univ _⟩⟩
  left_inv m := by
    apply Subtype.ext
    ext i
    simp [signs_spec]
  right_inv s := by
    apply Subtype.ext
    funext i
    by_cases h : x (scope v j i) = s.val i
    · simp [signs, h]
    · simp [signs, Bool.eq_not_iff.mpr h]

theorem one_spec (x : Node d → Bool) (v : Node d) (j : ℕ) (i b : Fin (d + 1)) :
    x (scope v j i) = signs x v j {b} i ↔ i = b := by simp [signs_spec]

end

end PoissonTree

end

end Papers.arxiv_2611_05981
