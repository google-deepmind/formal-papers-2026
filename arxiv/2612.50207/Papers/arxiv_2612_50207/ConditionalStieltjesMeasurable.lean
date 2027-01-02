/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ConditionalEdgeStieltjes
public import Papers.arxiv_2612_50207.FanJohnstoneOffsetRegularity
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic

/-! # Measurability of the conditional comparison transform -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory Set Matrix

/-- The chosen zero mode depends only on which of the finitely many entries vanish. -/
theorem schurZeroMode_measurable {n : ℕ} (hn : 0 < n) :
    Measurable (schurZeroMode hn) := by
  classical
  let pick (s : Fin n → Prop) : Fin n := if h : ∃ j, s j then h.choose else ⟨0,hn⟩
  let mask (y : Fin n → ℝ) (j : Fin n) := y j = 0
  have hm : Measurable mask := Measurable.of_eval fun j ↦
    measurableSet_setOfPred.mp (measurableSet_eq_fun (measurable_pi_apply j) measurable_const)
  exact (measurable_of_countable pick).comp hm

/-- At positive imaginary arguments the finite deterministic transform is measurable
in the weights and the spectral argument. Its defining equation has a Borel graph
and its upper half-plane solution is unique. -/
theorem finiteSignedStieltjes_measurable_upper {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {n : ℕ} {γ : ℝ} (hγ : 0 < γ) (r : Ω → Fin n → ℝ)
    (v : Ω → ℂ) (hr : Measurable r) (hv : Measurable v) (hpos : ∀ ω, 0 < (v ω).im) :
    Measurable (fun ω ↦ finiteSignedStieltjes γ (r ω) (v ω)) := by
  classical
  let f (ω : Ω) := (finiteEdgeMap_exists_upper hγ (r ω) (hpos ω)).choose
  have hf (ω) : 0 < (f ω).im ∧ finiteEdgeMapComplex γ (r ω) (f ω) = v ω :=
    (finiteEdgeMap_exists_upper hγ (r ω) (hpos ω)).choose_spec
  let G : Set (Ω × ℂ) := {s | 0 < s.2.im ∧ finiteEdgeMapComplex γ (r s.1) s.2 = v s.1}
  have hmap : Measurable (fun s : Ω × ℂ ↦ finiteEdgeMapComplex γ (r s.1) s.2) := by
    have hcoord (j : Fin n) : Measurable (fun s : Ω × ℂ ↦ (r s.1 j : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (((measurable_pi_apply j).comp hr).comp measurable_fst)
    unfold finiteEdgeMapComplex
    apply Measurable.add (measurable_const.div measurable_snd)
    apply Measurable.const_mul
    exact Finset.measurable_fun_sum _ fun j _ ↦ (hcoord j).div
      (measurable_const.add (measurable_snd.mul (hcoord j)))
  have hG : MeasurableSet G :=
    (measurableSet_lt measurable_const (Complex.continuous_im.measurable.comp measurable_snd)).inter
      (measurableSet_eq_fun hmap (hv.comp measurable_fst))
  have unique (a : Ω × ℂ) (h : a ∈ G) : a.2 = f a.1 :=
    finiteEdgeMap_upperBranch_unique γ (r a.1) h.1 (hf a.1).1 (hpos a.1) h.2 (hf a.1).2
  have hmf : Measurable f := by
    intro S hS
    have hid : f ⁻¹' S = Prod.fst '' (G ∩ Prod.snd ⁻¹' S) := by
      ext ω
      constructor
      · intro h
        exact ⟨(ω,f ω),⟨hf ω,h⟩,rfl⟩
      · rintro ⟨a,⟨ha,hs⟩,rfl⟩
        change f a.1 ∈ S
        rw [← unique a ha]
        exact hs
    rw [hid]
    apply (hG.inter (measurable_snd hS)).image_of_measurable_injOn measurable_fst
    intro a ha b hb heq
    exact Prod.ext heq ((unique a ha.1).trans ((congrArg f heq).trans (unique b hb.1).symm))
  have hid (ω) := finiteSignedStieltjes_eq_of_solution (r ω) hγ (hpos ω) (hf ω).1 (hf ω).2
  simpa only [hid] using (hmf.div_const (γ:ℂ))

/-- Measurability in the observed second view, including repeated zero eigenvalues.
Both projections may be applied to raw data before using this lemma. -/
theorem ridgeHatConditionalStieltjes_measurable {n p q : ℕ} (hn : 0<n) (hp : 0<p)
    {x y : ℝ} (hx : 0<x) (hy : 0<y) (c : Bool) (w : ℝ) (hw : 0<w) :
    Measurable (fun Y : Matrix (Fin n) (Fin q) ℝ ↦
      ridgeHatConditionalStieltjes p hn x y hy c Y ((w:ℂ)*Complex.I)) := by
  classical
  let : StandardBorelSpace (Matrix (Fin n) (Fin q) ℝ) :=
    inferInstanceAs (StandardBorelSpace (Fin n → Fin q → ℝ))
  let h := ridgeHatSpectrum (q := q) hn y hy
  let e := ridgeHatConditionalEdge (q := q) p hn x y hy
  let idx := fun Y ↦ schurZeroMode hn (h Y)
  let k := fun Y ↦ effectiveSchurHat c (h Y) (idx Y) (e Y)
  have hh : Measurable h := (ridgeHatSpectrum_continuous hn y hy).measurable
  have he : Measurable e := ridgeHatConditionalEdge_measurable hn hp hx hy
  have hi : Measurable idx := (schurZeroMode_measurable hn).comp hh
  have hk : Measurable k := by
    apply Measurable.of_eval
    intro j
    cases c with
    | false => exact (measurable_pi_apply j).comp hh
    | true =>
      simp only [k,effectiveSchurHat,ite_true, Function.update_apply]
      exact Measurable.ite (measurableSet_eq_fun measurable_const hi)
        (he.pow_const 2) ((measurable_pi_apply j).comp hh)
  apply finiteSignedStieltjes_measurable_upper (div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hn))
    (fun Y ↦ finiteSchurWeights (k Y) (e Y)) (fun Y ↦ (w:ℂ)*Complex.I - (e Y*x : ℝ))
  · exact Measurable.of_eval fun j ↦ he.sub (((measurable_pi_apply j).comp hk).div he)
  · exact measurable_const.sub (Complex.continuous_ofReal.measurable.comp (he.mul_const x))
  · simpa using fun (_ : Matrix (Fin n) (Fin q) ℝ) ↦ hw

end Papers.arxiv_2612_50207
