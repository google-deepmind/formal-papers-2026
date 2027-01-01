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

public import Papers.arxiv_2611_05981.BallDrawProduct
public import Papers.arxiv_2611_05981.TreeGibbsRoot

/-!
# Sampling the labels of a root star

We identify the three finite mark laws by their singleton masses. Reading the first
`N` marks of the infinite sequence gives the corresponding product law.
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory TreeUpdate Pinning GraphLaw Finset
open scoped NNReal ENNReal

variable {M : Type} {d N : ℕ} [MeasurableSpace M]

/-- Uniform marks translated by `f` have the weights used by the recursive tree law. -/
@[expose] def Represents (P : Policy d) (f : M → Signs d) :=
  ∀ s, ((uniformOn (Set.univ : Set M)).map f).real {s} = (marks P).wt s

theorem represents_of_injective [Fintype M] [MeasurableSingletonClass M]
    (P : Policy d) (f : M → Signs d) (hf : Function.Injective f)
    (hw : ∀ m, (marks P).wt (f m) = (Fintype.card M : ℝ)⁻¹)
    (hz : ∀ s, s ∉ Set.range f → (marks P).wt s = 0) : Represents P f := by
  intro s
  rw [measureReal_def, map_apply (measurable_of_finite f) (measurableSet_singleton _)]
  by_cases h : s ∈ Set.range f
  · obtain ⟨m, rfl⟩ := h
    have he : f ⁻¹' {f m} = {m} := Set.ext fun _ ↦ hf.eq_iff
    rw [he, TreeGibbs.uniform_singleton, ENNReal.toReal_ofReal (by positivity),
      hw]
  have he : f ⁻¹' {s} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun m hm ↦ h ⟨m, hm⟩
  rw [he, measure_empty, ENNReal.toReal_zero, hz s h]

theorem represents_ordinary (d : ℕ) : Represents (ordinary d) (flatten d).symm := by
  refine represents_of_injective _ _ (flatten d).symm.injective (fun m ↦ ?_) (fun s hs ↦ ?_)
  · simp [ordinary_marks, TreeGibbs.literal_wt]
  exact (hs ((flatten d).symm.surjective s)).elim

theorem represents_ordinary_not (d : ℕ) :
    Represents (ordinary d) (fun a : Fin (d + 1) → Bool ↦ (flatten d).symm (Bool.not ∘ a)) := by
  have h : Function.Involutive (fun a : Fin (d + 1) → Bool ↦ Bool.not ∘ a) :=
    fun a ↦ by funext i; simp
  refine represents_of_injective _ _ ((flatten d).symm.injective.comp h.injective)
    (fun m ↦ ?_) (fun s hs ↦ ?_)
  · simp [ordinary_marks, TreeGibbs.literal_wt]
  exact (hs (((flatten d).symm.surjective.comp h.surjective) s)).elim

theorem represents_planted (d : ℕ) :
    Represents (planted d) (fun m : PoissonTree.PlantedMark d ↦ (positions d).symm m.val) := by
  refine represents_of_injective _ _ ((positions d).symm.injective.comp Subtype.val_injective)
    (fun m ↦ ?_) (fun s hs ↦ ?_)
  · have h := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp m.property).1)
    simp [planted_marks, ← positions_card, h]
  rw [planted_marks, ite_eq_right]
  intro hp
  rw [← positions_card] at hp
  exact hs ⟨⟨positions d s, mem_erase.mpr ⟨card_pos.mp hp |>.ne_empty, mem_univ _⟩⟩,
    (positions d).symm_apply_apply s⟩

theorem represents_one (d : ℕ) :
    Represents (one d) (fun i : Fin (d + 1) ↦ (positions d).symm {i}) := by
  refine represents_of_injective _ _ (fun i j h ↦ ?_) (fun i ↦ ?_) (fun s hs ↦ ?_)
  · simpa using (positions d).symm.injective h
  · simp [one_marks, ← positions_card]
  rw [one_marks, ite_eq_right]
  intro hp
  rw [← positions_card] at hp
  obtain ⟨i, hi⟩ := card_eq_one.mp hp
  exact hs ⟨i, by simp only [← hi, Equiv.symm_apply_apply]⟩

theorem fair_integral (g : Bool → ℝ) :
    ∫ b, g b ∂uniformOn (Set.univ : Set Bool) = E fair g := by
  rw [integral_fintype Integrable.of_finite, E]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [measureReal_def, TreeGibbs.uniform_singleton, fair_wt]
  norm_num

variable [MeasurableSingletonClass M] [Finite M] [Nonempty M]

theorem marks_integral {P : Policy d} {f : M → Signs d} (hf : Represents P f)
    (g : (Fin N → Signs d) → ℝ) :
    ∫ x, g (fun i ↦ f (x i.val)) ∂(infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set M)) =
      E (iid (marks P) N) g := by
  let μ := uniformOn (Set.univ : Set M)
  have hm : Measurable (fun (x : ℕ → M) (i : Fin N) ↦ f (x i.val)) :=
    .of_eval fun _ ↦ (measurable_of_finite f).comp (measurable_pi_apply _)
  have he : (infinitePi fun _ : ℕ ↦ μ).map (fun x (i : Fin N) ↦ f (x i.val)) =
      Measure.pi fun _ ↦ μ.map f := by
    have hs := TreeGibbs.pull_injective μ (Fin.val_injective (n := N))
    have ht := infinitePi_map_pi (fun _ : Fin N ↦ μ) (fun _ ↦ measurable_of_finite f)
    have ht' : Measurable (fun (x : Fin N → M) i ↦ f (x i)) :=
      .of_eval fun i ↦ (measurable_of_finite f).comp (measurable_pi_apply i)
    rw [← infinitePi_eq_pi]
    rw [← hs, Measure.map_map ht' (by fun_prop)] at ht
    exact ht
  rw [← integral_map hm.aemeasurable (measurable_of_finite g).aestronglyMeasurable, he,
    integral_fintype Integrable.of_finite, E]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [measureReal_def, pi_singleton, ENNReal.toReal_prod, smul_eq_mul]
  exact congrArg (· * g s) (prod_congr rfl fun i _ ↦ hf (s i))

end

end

end Papers.arxiv_2611_05981.BallLimit
