/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.BandEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! Closure under approximation, with no uniform lower bound on the probabilities. -/
noncomputable section
open Complex Real Filter Set Metric Topology Asymptotics
namespace QuantumLearning.Band
open MeasureTheory

/-- `minorant` is given by `p*Real.log p - p*Real.log (q+ε) + (q-p)`. -/
def minorant (ε p q : ℝ) := p*Real.log p - p*Real.log (q+ε) + (q-p)

variable {p q ε : ℝ}

lemma minorant_at_zero (hp : 0 ≤ p) (h : 0 < p → 0 < q) :
    minorant 0 p q = atom p q := by
  rcases hp.eq_or_lt with he|hp
  · subst p
    simp [atom,minorant]
  rw [atom_formula hp,Real.log_div hp.ne' (h hp).ne',mul_sub,minorant,add_zero]

lemma minorant_le (hp : 0 ≤ p) (hq : 0 ≤ q) (hε : 0 < ε) :
    ENNReal.ofReal (minorant ε p q) ≤ extAtom p q := by
  unfold extAtom
  split_ifs with h
  · exact le_top
  apply ENNReal.ofReal_le_ofReal
  have hr : 0 < p → 0 < q := fun h' => hq.lt_of_ne fun he => h ⟨h',he.symm⟩
  rw [← minorant_at_zero hp hr]
  rcases hp.eq_or_lt with he|hp
  · simp [←he,minorant]
  have hl := Real.log_le_log (hr hp) (le_add_of_nonneg_right hε.le)
  simp only [minorant,add_zero]
  linarith only [mul_le_mul_of_nonneg_left hl hp.le]

lemma minorant_limit (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Tendsto (fun ε => ENNReal.ofReal (minorant ε p q)) (𝓝[>] 0) (𝓝 (extAtom p q)) := by
  unfold extAtom
  split_ifs with h
  · obtain ⟨hp,rfl⟩ := h
    have ht := (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_mul_const hp
    have hc := ENNReal.tendsto_ofReal_atTop.comp
      (((tendsto_const_nhds (x := p*Real.log p)).add_atTop ht).atTop_add (tendsto_const_nhds (x :=
          -p)))
    refine hc.congr (fun ε => ?_)
    simp [minorant,sub_eq_add_neg,mul_comm]
  · have hr : 0 < p → 0 < q := fun h' => hq.lt_of_ne fun he => h ⟨h',he.symm⟩
    rw [← minorant_at_zero hp hr]
    apply ENNReal.tendsto_ofReal
    apply ContinuousAt.continuousWithinAt
    rcases hp.eq_or_lt with he|hp
    · simp [←he,minorant,continuousAt_const]
    have hh : ContinuousAt (fun ε => Real.log (q+ε)) 0 :=
      ContinuousAt.log (by fun_prop) (by simpa using (hr hp).ne')
    unfold minorant
    fun_prop

lemma minorant_tendsto {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 p))
    (hb : Tendsto b atTop (𝓝 q)) (hq : 0 ≤ q) (hε : 0 < ε) :
    Tendsto (fun n => ENNReal.ofReal (minorant ε (a n) (b n))) atTop
      (𝓝 (ENNReal.ofReal (minorant ε p q))) := by
  have hu := Real.continuous_mul_log.continuousAt.tendsto.comp ha
  have hv := (hb.add_const ε).log (add_pos_of_nonneg_of_pos hq hε).ne'
  exact ENNReal.tendsto_ofReal ((hu.sub (ha.mul hv)).add (hb.sub ha))

variable {ι : Type*} [Fintype ι]

theorem entropy_lsc {P Q : ℕ → ι → ℝ} {p q : ι → ℝ}
    (hp : ∀ n i, 0 ≤ P n i) (hq : ∀ n i, 0 ≤ Q n i)
    (hP : ∀ i, Tendsto (fun n => P n i) atTop (𝓝 (p i)))
    (hQ : ∀ i, Tendsto (fun n => Q n i) atTop (𝓝 (q i))) :
    entropy p q ≤ liminf (fun n => entropy (P n) (Q n)) atTop := by
  have hp' (i : ι) := ge_of_tendsto (hP i) (Eventually.of_forall (fun n => hp n i))
  have hq' (i : ι) := ge_of_tendsto (hQ i) (Eventually.of_forall (fun n => hq n i))
  refine le_of_tendsto (tendsto_finsetSum Finset.univ (fun i _ =>
    minorant_limit (hp' i) (hq' i))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hc := tendsto_finsetSum Finset.univ (fun i _ =>
    minorant_tendsto (hP i) (hQ i) (hq' i) (show 0 < ε from hε))
  rw [← hc.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall (fun n => Finset.sum_le_sum fun i _ =>
    minorant_le (hp n i) (hq n i) hε))

variable {p : ι → ℝ} {q : ι → ℝ → ℝ}

theorem entropy_measurable (L : Laws p q) :
    Measurable (fun x => entropy p (fun i => q i x)) := by
  apply Finset.measurable_fun_sum
  intro i _
  have hm := (L.cont i).measurable
  by_cases h : 0 < p i
  · simp only [extAtom,h,true_and]
    refine Measurable.ite (measurableSet_eq_fun hm measurable_const)
      measurable_const (ENNReal.measurable_ofReal.comp ?_)
    simp only [atom,logGain,ite_eq_right h.ne']
    exact (measurable_const.mul
      (((Real.measurable_log.comp (hm.div_const _)).neg.div_const _).mul measurable_const)).add
       (hm.sub measurable_const)
  · have h0 := (L.p0 i).antisymm (le_of_not_gt h)
    simpa [extAtom,atom,←h0,Function.comp_def] using ENNReal.measurable_ofReal.comp hm

/-- The cost bound in the closure of the analytic model. Pointwise
convergence of the laws suffices, and the null law may change. -/
theorem entropy_closure {P : ℕ → ι → ℝ} {Q : ℕ → ι → ℝ → ℝ}
    {f : ℕ → ι → ℂ → ℂ} {E : ℕ → ℝ}
    (L : ∀ n, Laws (P n) (Q n)) (R : ∀ n, Readout (f n) (P n) (E n))
    (h : ∀ n i x, ‖f n i (edge x)‖ ^ 2 ≤ P n i * Q n i x)
    (hP : ∀ i, Tendsto (fun n => P n i) atTop (𝓝 (p i)))
    (hQ : ∀ i x, Tendsto (fun n => Q n i x) atTop (𝓝 (q i x))) :
    (∫⁻ x : ℝ, entropy p (fun i => q i x)) ≤
      liminf (fun n => ENNReal.ofReal (2*π*E n)) atTop := by
  have ht (x : ℝ) := entropy_lsc (fun n i => (L n).p0 i) (fun n i => (L n).q0 i x)
    hP (fun i => hQ i x)
  exact (lintegral_mono ht).trans ((lintegral_liminf_le
    (fun n => entropy_measurable (L n))).trans
      (liminf_le_liminf (Eventually.of_forall fun n => entropy_integral (L n) (R n) (h n))))

theorem entropy_standard (L : Laws p q) (x : ℝ)
    (hs : ∀ i, 0 < p i → 0 < q i x) :
    entropy p (fun i => q i x) = ENNReal.ofReal (∑ i, p i * Real.log (p i / q i x)) := by
  have he (i : ι) : extAtom (p i) (q i x) = ENNReal.ofReal (atom (p i) (q i x)) :=
    ite_eq_right (fun h => (hs i h.1).ne' h.2)
  have ha (i : ι) : atom (p i) (q i x) =
      p i * Real.log (p i / q i x) + (q i x - p i) := by
    rcases (L.p0 i).eq_or_lt with h0|hp
    · simp [atom,←h0]
    exact atom_formula hp
  simp only [entropy,he]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => atom_nonneg (L.p0 i) (L.q0 i x) (hs i))]
  simp only [ha,Finset.sum_add_distrib,Finset.sum_sub_distrib,L.p1,L.q1,sub_self,add_zero]

theorem entropy_singular (p q : ι → ℝ) (i : ι) (hp : 0 < p i) (hq : q i = 0) :
    entropy p q = ⊤ :=
  ENNReal.sum_eq_top.mpr ⟨i,Finset.mem_univ _,ite_eq_left ⟨hp,hq⟩⟩

end QuantumLearning.Band
end

end Papers.quantum_learning_and_measurement
