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

public import Papers.arxiv_2611_05981.PlantedRecInput

/-!
# Measurable tests of root weights
-/

namespace Papers.arxiv_2611_05981.PlantedRec

public section

noncomputable section

open Real Filter MeasureTheory Pinning Weak
open scoped Topology ENNReal

/-- Both root weights are probabilities. -/
@[expose] def Box (w : ℝ × ℝ) := w.1 ∈ Set.Icc (0 : ℝ) 1 ∧ w.2 ∈ Set.Icc (0 : ℝ) 1

/-- The elementary move under a given root sign. -/
@[expose] def drop (b : Bool) (w : ℝ × ℝ) (q : BitProb) :=
  if b then (w.1, (1 - (q : ℝ)) * w.2) else ((1 - (q : ℝ)) * w.1, w.2)

theorem drop_continuous (b : Bool) :
    Continuous (fun x : (ℝ × ℝ) × BitProb ↦ drop b x.1 x.2) := by
  cases b <;> simp only [drop, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

variable {f g : Score} {w : ℝ × ℝ} {C : ℝ}

theorem Box.drop_mem (hw : Box w) (b : Bool) (q : BitProb) : Box (drop b w q) := by
  have h {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : (1 - (q : ℝ)) * x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (sub_nonneg.mpr q.property.2) hx.1,
      (mul_le_of_le_one_left hx.1 (sub_le_self _ q.property.1)).trans hx.2⟩
  cases b
  · exact ⟨h hw.1, hw.2⟩
  exact ⟨hw.1, h hw.2⟩

theorem unit_box : Box (1, 1) := ⟨⟨zero_le_one, le_rfl⟩, zero_le_one, le_rfl⟩

/-- A bounded Borel test on the space of nonnegative root weights. -/
structure Good (f : Score) (C : ℝ) : Prop where
  meas : Measurable f
  bound : ∀ w, Box w → |f w| ≤ C

/-- The test vanishes when either assignment is impossible. -/
@[expose] def Killed (f : Score) := ∀ w, Box w → (w.1 = 0 ∨ w.2 = 0) → f w = 0

theorem probe_good {ψ : BitProb → ℝ} (hm : Measurable ψ) (hb : ∀ q, |ψ q| ≤ C) :
    Good (probe ψ) C where
  meas := by
    unfold probe
    have := continuous_clamp.measurable
    fun_prop
  bound w hw := by
    rw [probe, abs_mul, abs_of_nonneg (div_nonneg (add_nonneg hw.1.1 hw.2.1) (by norm_num))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hw.1.2, hw.2.2])).trans
      (hb _)

theorem probe_killed {ψ : BitProb → ℝ} (hz : ψ 0 = 0) (ho : ψ 1 = 0) : Killed (probe ψ) := by
  intro w _ h
  have h0 : clamp 0 = 0 := clamp_val (0 : BitProb)
  have h1 : clamp 1 = 1 := clamp_val (1 : BitProb)
  by_cases he : w.2 = 0
  · simp [probe, he, h0, hz]
  simp [probe, h.resolve_right he, div_self he, h1, ho]

theorem move_meas (hm : Measurable f) :
    Measurable (fun z : (ℝ × ℝ) × BitProb ↦ move f z.1 z.2) := by
  exact ((hm.comp (drop_continuous false).measurable).add
    (hm.comp (drop_continuous true).measurable)).div_const _

theorem move_at (hm : Measurable f) (w : ℝ × ℝ) : Measurable (move f w) :=
  (move_meas hm).comp (measurable_const.prodMk measurable_id)

theorem move_zero (f : Score) (w : ℝ × ℝ) : move f w 0 = f w := by simp [move]

theorem Killed.move_one (h : Killed f) (hw : Box w) : move f w 1 = 0 := by
  have h₁ := h (drop false w 1) (hw.drop_mem _ _) (Or.inl (by simp [drop]))
  have h₂ := h (drop true w 1) (hw.drop_mem _ _) (Or.inr (by simp [drop]))
  change (f (drop false w 1) + f (drop true w 1)) / 2 = 0
  rw [h₁, h₂, add_zero, zero_div]

theorem Killed.move_axis (h : Killed f) (hw : Box w) (he : w.1 = 0 ∨ w.2 = 0) (q : BitProb) :
    move f w q = 0 := by
  have hz (b : Bool) : f (drop b w q) = 0 := by
    apply h _ (hw.drop_mem _ _)
    rcases he with he|he <;> cases b <;> simp [drop, he]
  change (f (drop false w q) + f (drop true w q)) / 2 = 0
  rw [hz, hz, add_zero, zero_div]

theorem move_bound (hb : ∀ w, Box w → |f w| ≤ C) (hw : Box w) (q : BitProb) :
    |move f w q| ≤ C := by
  rw [move, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    ((abs_add_le _ _).trans ((add_le_add (hb _ (hw.drop_mem false q))
      (hb _ (hw.drop_mem true q))).trans_eq (by ring)))

/-- The operator at one auxiliary clause. -/
@[expose] def clause (σ : ProbabilityMeasure BitProb) (f : Score) (w : ℝ × ℝ) :=
  mean σ (move f w)

theorem Good.clause_good (h : Good f C) (σ : ProbabilityMeasure BitProb) :
    Good (clause σ f) C where
  meas := (StronglyMeasurable.integral_prod_right (f := move f)
    (move_meas h.meas).stronglyMeasurable).measurable
  bound _ hw := mean_abs _ (move_bound h.bound hw)

theorem Killed.clause_killed (h : Killed f) (σ : ProbabilityMeasure BitProb) :
    Killed (clause σ f) := by
  intro w hw he
  rw [clause, funext (h.move_axis hw he), mean_const]

end

end

end Papers.arxiv_2611_05981.PlantedRec
