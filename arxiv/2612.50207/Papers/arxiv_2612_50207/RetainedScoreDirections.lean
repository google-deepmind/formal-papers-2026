/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianTwoDeletedDirection
import Mathlib.Tactic

/-! # Separately normalized score directions from retained observations -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp MeasureTheory ProbabilityTheory NormedSpace

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "X" => EuclideanSpace ℝ (Fin p)
local notation "Y" => EuclideanSpace ℝ (Fin q)
local notation "E" => EuclideanSpace ℝ I
local notation "N" => Fintype.card I
local notation "design" r => viewData (observationColumns r) id

/-- Separately normalize the coefficient blocks. A zero block receives the specified
fixed direction for its view. -/
noncomputable def blockScoreDirection (fallback : X × Y) (w : I → ℝ) : X × Y :=
  let a := toLp 2 (w ∘ Sum.inl)
  let b := toLp 2 (w ∘ Sum.inr)
  (if a = 0 then fallback.1 else normalize a, if b = 0 then fallback.2 else normalize b)

theorem blockScoreDirection_eq_of_unit (fallback : X × Y) (w : I → ℝ)
    (h : HasUnitBlocks (normalizeBlocks w)) :
    blockScoreDirection fallback w =
      (toLp 2 (normalizeBlocks w ∘ Sum.inl), toLp 2 (normalizeBlocks w ∘ Sum.inr)) := by
  have ha : ‖normalize (toLp 2 (w ∘ Sum.inl))‖ = 1 := h.1
  have hb : ‖normalize (toLp 2 (w ∘ Sum.inr))‖ = 1 := h.2
  simp only [blockScoreDirection, ite_eq_right (norm_normalize_eq_one_iff.mp ha),
    ite_eq_right (norm_normalize_eq_one_iff.mp hb)]
  rfl

theorem blockScoreDirection_norm_le_one (fallback : X × Y) (w : I → ℝ)
    (ha : ‖fallback.1‖ ≤ 1) (hb : ‖fallback.2‖ ≤ 1) :
    ‖(blockScoreDirection fallback w).1‖ ≤ 1 ∧ ‖(blockScoreDirection fallback w).2‖ ≤ 1 := by
  dsimp only [blockScoreDirection]
  constructor
  · split_ifs with h
    · exact ha
    · exact (norm_normalize h).le
  · split_ifs with h
    · exact hb
    · exact (norm_normalize h).le

/-- Unit fallbacks give unit directions even at a zero coefficient block. -/
theorem blockScoreDirection_norm_eq_one (fallback : X × Y) (w : I → ℝ)
    (ha : ‖fallback.1‖ = 1) (hb : ‖fallback.2‖ = 1) :
    ‖(blockScoreDirection fallback w).1‖ = 1 ∧ ‖(blockScoreDirection fallback w).2‖ = 1 := by
  dsimp only [blockScoreDirection]
  constructor
  · split_ifs with h
    · exact ha
    · exact norm_normalize h
  · split_ifs with h
    · exact hb
    · exact norm_normalize h

private theorem measurable_normalized_fallback {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun a : EuclideanSpace ℝ (Fin d) ↦ if a = 0 then c else normalize a) := by
  apply Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
  change Measurable (fun a : EuclideanSpace ℝ (Fin d) ↦ ‖a‖⁻¹ • a)
  fun_prop

theorem measurable_blockScoreDirection (fallback : X × Y) : Measurable (blockScoreDirection fallback) := by
  have h {d : ℕ} (f : Fin d → I) : Measurable (fun w : I → ℝ ↦ toLp 2 (w ∘ f)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp
      (Measurable.of_eval fun j ↦ measurable_pi_apply (f j))
  exact ((measurable_normalized_fallback fallback.1).comp (h Sum.inl)).prodMk
    ((measurable_normalized_fallback fallback.2).comp (h Sum.inr))

/-- Directions for the fit omitting row i, with fixed zero-block conventions. -/
noncomputable def oneDeletedScoreDirection (dim : 2 ≤ N) (x y : ℝ)
    (fallback : X × Y) (r : Fin n → E) (i : Fin n) : X × Y :=
  blockScoreDirection fallback (selectedRidgeDirection x y ((0 : Fin 2).castLE dim)
    (leaveOneOutGram (design r) i))

/-- Directions for the fit omitting i and j; both samples retain the original divisor n. -/
noncomputable def twoDeletedScoreDirection (dim : 2 ≤ N) (x y : ℝ)
    (fallback : X × Y) (r : Fin n → E) (i j : Fin n) : X × Y :=
  blockScoreDirection fallback (selectedRidgeDirection x y ((0 : Fin 2).castLE dim)
    (leaveTwoOutGram (design r) i j))

theorem measurable_oneDeletedScoreDirection (dim : 2 ≤ N) (x y : ℝ)
    (fallback : X × Y) (i : Fin n) :
    Measurable (fun r ↦ oneDeletedScoreDirection dim x y fallback r i) :=
  (measurable_blockScoreDirection fallback).comp ((measurable_selectedRidgeDirection x y _).comp
    (measurable_leaveOneOutGram_rows i))

theorem measurable_twoDeletedScoreDirection (dim : 2 ≤ N) (x y : ℝ)
    (fallback : X × Y) (i j : Fin n) :
    Measurable (fun r ↦ twoDeletedScoreDirection dim x y fallback r i j) :=
  (measurable_blockScoreDirection fallback).comp ((measurable_selectedRidgeDirection x y _).comp
    (measurable_leaveTwoOutGram_rows i j))

/-- Both deletion fits are functions of the observations other than i. Their joint value is
independent of row i, even though the fits use overlapping data. -/
theorem deletedScoreDirections_indep_row {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (R : Fin n → Ω → E) (hi : iIndepFun R P)
    (hm : ∀ i, AEMeasurable (R i) P) (dim : 2 ≤ N) (x y : ℝ)
    (fallback : X × Y) (i j : Fin n) :
    let T := fun ω ↦ (oneDeletedScoreDirection dim x y fallback (fun l ↦ R l ω) i,
      twoDeletedScoreDirection dim x y fallback (fun l ↦ R l ω) i j)
    AEMeasurable T P ∧ IndepFun T (R i) P := by
  let s := Finset.univ.erase i
  let t := s.erase j
  let Z := retainedRows R s
  let zt (l : t) : s := ⟨l.val, Finset.mem_of_mem_erase l.property⟩
  let g (z : s → E) := retainedGram s (fun l ↦ ofLp (z l)) id
  let h (z : s → E) := retainedGram t (fun l ↦ ofLp (z (zt l))) id
  let f := fun G ↦ blockScoreDirection fallback
    (selectedRidgeDirection x y ((0 : Fin 2).castLE dim) G)
  have hf : Measurable f := (measurable_blockScoreDirection fallback).comp
    (measurable_selectedRidgeDirection x y _)
  have hg : Measurable g := by
    apply Measurable.of_eval
    intro a
    apply Measurable.of_eval
    intro b
    change Measurable (fun z : s → E ↦ (n:ℝ)⁻¹ * ∑ l : s, z l a * z l b)
    fun_prop
  have hh : Measurable h := by
    apply Measurable.of_eval
    intro a
    apply Measurable.of_eval
    intro b
    change Measurable (fun z : s → E ↦ (n:ℝ)⁻¹ * ∑ l : t, z (zt l) a * z (zt l) b)
    fun_prop
  let F := fun z ↦ (f (g z), f (h z))
  have hF : Measurable F := (hf.comp hg).prodMk (hf.comp hh)
  have hZ : AEMeasurable Z P := .of_eval fun l ↦ hm l
  have hd : Disjoint s {i} := by simp [s]
  have his := hi.indepFun_finset₀ s {i} hd hm
  have hI : IndepFun Z (R i) P :=
    his.comp measurable_id (measurable_pi_apply (⟨i, by simp⟩ : ↥({i} : Finset (Fin n))))
  exact ⟨hF.comp_aemeasurable hZ, hI.comp hF measurable_id⟩

end Papers.arxiv_2612_50207
