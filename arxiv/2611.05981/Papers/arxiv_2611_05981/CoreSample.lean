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

public import Papers.arxiv_2611_05981.CoreRow

/-!
# Independent finite profiles from the Poisson experiment
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open PoissonSupport SoftField Augmentation Neighborhood
open MeasureTheory
open scoped NNReal ENNReal

variable {n d k : ℕ} {U V T H : Finset (Fin n)} {v : Fin n}
  {r : Fin n → Row n}
  {a : ℝ≥0} {h : d + 1 ≤ n}

section

variable {Ω B : Type} [MeasurableSpace Ω] [Fintype B]

open scoped Classical in
theorem finite_pr (μ : Measure Ω) [IsProbabilityMeasure μ] (g : Ω → B)
    (hm : ∀ b, MeasurableSet {x | g x = b}) (P : B → Prop) :
    μ.real {x | P (g x)} = ∑ b with P b, μ.real {x | g x = b} := by
  let s := univ.filter P
  let f := fun b ↦ {x | g x = b}
  have he : {x | P (g x)} = ⋃ b ∈ s, f b := by
    ext
    simp [s, f]
  rw [he]
  apply measureReal_biUnion_finset _ (fun b _ ↦ hm b)
  intro i _ j _ hij
  exact Set.disjoint_left.mpr fun _ hi hj ↦ hij (Eq.trans (Eq.symm hi) hj)

end

/-- Read only the observed portion of a partner sequence. -/
@[expose] def readRow (z : ℕ × (ℕ → Partners d v)) := profile (bag (observed z).2)

theorem row_event (v : Fin n) (d : ℕ) (P : Row n → Prop) :
    {z : ℕ × (ℕ → Partners d v) | P (readRow z)} =
      ⋃ c : Cloud (Partners d v), {z | observed z = c ∧ P (profile (bag c.2))} := by
  ext z
  simp [readRow]

theorem row_meas (v : Fin n) (d : ℕ) (P : Row n → Prop) :
    MeasurableSet {z : ℕ × (ℕ → Partners d v) | P (readRow z)} := by
  rw [row_event]
  apply MeasurableSet.iUnion
  intro c
  by_cases h : P (profile (bag c.2))
  · simpa [h] using observed_meas c
  · simp [h]

/-- Law of a single row of capped counts. -/
@[expose] def source (h : d + 1 ≤ n) (a : ℝ≥0) (v : Fin n) : Dist (Row n) where
  wt b := (atVariable h a v).real {z | readRow z = b}
  pos _ := measureReal_nonneg
  total := by
    simpa using (finite_pr (atVariable h a v) readRow
      (fun b ↦ row_meas v d (· = b)) (fun _ ↦ True)).symm

theorem source_pr (h : d + 1 ≤ n) (a : ℝ≥0) (v : Fin n) (P : Row n → Prop) :
    (source h a v).pr P =
      avg (weight (rate a v)) (fun c : Cloud (Partners d v) ↦ hit P (profile (bag c.2))) := by
  classical
  rw [Dist.pr, source]
  change (∑ b with P b, (atVariable h a v).real {z | readRow z = b}) = _
  rw [← finite_pr _ readRow (fun b ↦ row_meas v d (· = b)), row_event]
  let f := fun c : Cloud (Partners d v) ↦ {z | observed z = c ∧ P (profile (bag c.2))}
  have hm (c) : MeasurableSet (f c) := by
    by_cases hp : P (profile (bag c.2))
    · simpa [f, hp] using observed_meas c
    · simp [f, hp]
  have hd : Pairwise (fun c e ↦ Disjoint (f c) (f e)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun z hi hj ↦ hij (hi.1.symm.trans hj.1)
  rw [Measure.real, measure_iUnion hd hm,
    ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _), avg]
  refine tsum_congr fun c ↦ ?_
  by_cases hp : P (profile (bag c.2))
  · simpa [f, hit, hp, Measure.real] using observed_weight h a c
  · simp [f, hit, hp]

theorem profiles_eq (r : Fin n → Row n) :
    {ω : Sample n d | profiles ω = r} =
      Set.pi (↑(univ : Finset (Fin n))) (fun v ↦
        {z : ℕ × (ℕ → Partners d v) | readRow z = r v}) := by
  ext ω
  simp [funext_iff, profiles, rows, readRow, Set.mem_pi]

theorem profiles_meas (r : Fin n → Row n) :
    MeasurableSet {ω : Sample n d | profiles ω = r} := by
  rw [profiles_eq]
  exact MeasurableSet.pi univ.finite_toSet.countable fun i _ ↦ row_meas i d (· = r i)

theorem profiles_law (h : d + 1 ≤ n) (a : ℝ≥0) (P : (Fin n → Row n) → Prop) :
    (law h a).real {ω | P (profiles ω)} = (draw (source h a)).pr P := by
  rw [finite_pr _ profiles profiles_meas, Dist.pr]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [profiles_eq, law, Measure.real, Measure.pi_pi_finset, ENNReal.toReal_prod]
  rfl

end

end

end Papers.arxiv_2611_05981.CoreLaw
