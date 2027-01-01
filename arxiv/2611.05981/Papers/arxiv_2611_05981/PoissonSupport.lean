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

public import Papers.arxiv_2611_05981.Basic
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Poisson clauses with one true literal

Definition 2.2 with clause width `d + 1`. Each variable has a count and a stream of
independent partner sets. Only the initial segment of the indicated length is read.
-/

namespace Papers.arxiv_2611_05981

public section

namespace PoissonSupport

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

noncomputable section

variable {n d : ℕ}

/-- Sets of the other `d` variables of a clause forced at `v`. -/
abbrev Partners (d : ℕ) (v : Fin n) := ↥(powersetCard d (univ.erase v))

theorem card_partners (d : ℕ) (v : Fin n) :
    Fintype.card (Partners d v) = (n - 1).choose d := by
  rw [Fintype.card_coe, card_powersetCard, card_erase_of_mem (mem_univ v), card_fin]

theorem partners_nonempty (h : d + 1 ≤ n) (v : Fin n) : Nonempty (Partners d v) := by
  rw [← Fintype.card_pos_iff, card_partners]
  exact Nat.choose_pos (by omega)

/-- Random inputs for all the variables. -/
abbrev Sample (n d : ℕ) := (v : Fin n) → ℕ × (ℕ → Partners d v)

/-- The random count and independent potential marks at a single variable. -/
@[expose] def atVariable (_h : d + 1 ≤ n) (a : ℝ≥0) (v : Fin n) :
    Measure (ℕ × (ℕ → Partners d v)) :=
  (poissonMeasure a).prod
    (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set (Partners d v)))

instance prob_atVariable (h : d + 1 ≤ n) (a : ℝ≥0) (v : Fin n) :
    IsProbabilityMeasure (atVariable h a v) := by
  let := partners_nonempty h v
  unfold atVariable
  infer_instance

/-- Definition 2.2. Different variables have independent clause lists. -/
@[expose] def law (h : d + 1 ≤ n) (a : ℝ≥0) : Measure (Sample n d) := Measure.pi (atVariable h a)

instance prob_law (h : d + 1 ≤ n) (a : ℝ≥0) : IsProbabilityMeasure (law h a) := by
  unfold law
  infer_instance

theorem count_law (h : d + 1 ≤ n) (a : ℝ≥0) (v : Fin n) :
    MeasurePreserving (fun ω : Sample n d ↦ (ω v).1) (law h a) (poissonMeasure a) := by
  let := partners_nonempty h v
  exact measurePreserving_fst.comp (measurePreserving_eval (atVariable h a) v)

theorem partner_law (h : d + 1 ≤ n) (a : ℝ≥0) (v : Fin n) (j : ℕ) :
    MeasurePreserving (fun ω : Sample n d ↦ (ω v).2 j) (law h a)
      (uniformOn (Set.univ : Set (Partners d v))) := by
  let := partners_nonempty h v
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦
    uniformOn (Set.univ : Set (Partners d v))) j).comp
    (measurePreserving_snd.comp (measurePreserving_eval (atVariable h a) v))

/-- Give the parent its matching sign and every other variable the opposite sign. -/
@[expose] def clause (x : Assignment n) (v : Fin n) (s : Partners d v) : Clause n :=
  ⟨insert v s.val, fun u ↦ if u = v then x u else !x u⟩

theorem clause_width (x : Assignment n) (v : Fin n) (s : Partners d v) :
    (clause x v s).vars.card = d + 1 := by
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp s.property
  have hv : v ∉ s.val := fun hm ↦ (mem_erase.mp (hs hm)).1 rfl
  exact (card_insert_of_notMem hv).trans (congrArg Nat.succ hc)

theorem clause_forces (x : Assignment n) (v : Fin n) (s : Partners d v) :
    Forces (clause x v s) x v := by
  ext u
  by_cases hu : u = v <;> simp [clause, hu]

/-- Occurrences with the identity of their unique true literal. -/
abbrev Occurrences (ω : Sample n d) := (v : Fin n) × Fin (ω v).1

/-- Number each occurrence, keeping all repetitions. -/
@[expose] def index (ω : Sample n d) : Fin (∑ v, (ω v).1) ≃ Occurrences ω :=
  (Fintype.equivFinOfCardEq (α := Occurrences ω) (by simp [Fintype.card_sigma])).symm

/-- The formula sampled by the law at a given assignment. -/
@[expose] def formula (x : Assignment n) (ω : Sample n d) : Formula n (∑ v, (ω v).1) :=
  fun j ↦ clause x (index ω j).1 ((ω (index ω j).1).2 (index ω j).2.val)

theorem formula_spec (x : Assignment n) (ω : Sample n d) (j : Fin (∑ v, (ω v).1)) :
    (formula x ω j).vars.card = d + 1 ∧ Forces (formula x ω j) x (index ω j).1 :=
  ⟨clause_width _ _ _, clause_forces _ _ _⟩

/-- The sampler's count is the number of occurrences forcing that variable. -/
theorem count_eq (x : Assignment n) (ω : Sample n d) (v : Fin n) :
    #{j | Forces (formula x ω j) x v} = (ω v).1 := by
  have he (j : Fin (∑ v, (ω v).1)) :
      Forces (formula x ω j) x v ↔ (index ω j).1 = v := by
    unfold Forces
    rw [show sat (formula x ω j) x = _ from (formula_spec x ω j).2, singleton_inj]
  symm
  calc
    _ = (univ : Finset (Fin (ω v).1)).card := (card_fin _).symm
    _ = _ := by
      apply card_bij (fun j _ ↦ (index ω).symm ⟨v, j⟩)
      · intro j _
        simp [he]
      · intro i _ j _ h
        simpa using (index ω).symm.injective h
      · intro j hj
        obtain ⟨⟨u, i⟩, rfl⟩ := (index ω).symm.surjective j
        have huv := (he _).mp (mem_filter.mp hj).2
        simp only [Equiv.apply_symm_apply] at huv
        subst u
        exact ⟨i, mem_univ _, rfl⟩

theorem satisfies (x : Assignment n) (ω : Sample n d) : Satisfies (formula x ω) univ x := by
  intro j _
  rw [show sat (formula x ω j) x = _ from (formula_spec x ω j).2]
  exact singleton_nonempty _

end

end PoissonSupport

end

end Papers.arxiv_2611_05981
