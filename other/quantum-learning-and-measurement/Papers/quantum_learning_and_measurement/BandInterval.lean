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

public import Papers.quantum_learning_and_measurement.BandSteps
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! From step-function certificates to continuous logarithmic gains. -/
noncomputable section
open Complex Real Filter Set Metric Topology Asymptotics
namespace QuantumLearning.Band

open MeasureTheory

lemma gain_append (q r : List Strip) (x : ℝ) : gain (q++r) x = gain q x + gain r x := by
  induction q with
  | nil => simp [gain]
  | cons s q ih => simp [gain,ih,add_assoc]

lemma area_append (q r : List Strip) : area (q++r) = area q + area r := by
  induction q with
  | nil => simp [area]
  | cons s q ih => simp [area,ih,add_assoc]

variable {ι : Type*} {a b c ε : ℝ} {g : ι → ℝ → ℝ} {q r : ι → List Strip}

/-- Fields of `Below` for the companion construction: `off`, `onBand`, `errors`. -/
structure Below (q : ι → List Strip) (g : ι → ℝ → ℝ) (ε a b : ℝ) : Prop where
  /-- `Below.off` has type `∀ x ∉ Ioo a b, ∀ i, gain (q i) x = 0`. -/
  off : ∀ x ∉ Ioo a b, ∀ i, gain (q i) x = 0
  /-- `Below.onBand` has type `∀ x ∈ Ioo a b, (∀ i, gain (q i) x = 0) ∨ ∀ i, gain (q i) x ≤ g i
  x`. -/
  onBand : ∀ x ∈ Ioo a b, (∀ i, gain (q i) x = 0) ∨ ∀ i, gain (q i) x ≤ g i x
  /-- `Below.errors` has type `∀ i, (∫ x in a..b, g i x) ≤ π * area (q i) + ε * (b-a)`. -/
  errors : ∀ i, (∫ x in a..b, g i x) ≤ π * area (q i) + ε * (b-a)

lemma Below.join (h1 : Below q g ε a c) (h2 : Below r g ε c b) (hac : a < c) (hcb : c < b)
    (hg : ∀ i, Continuous (g i)) : Below (fun i => q i ++ r i) g ε a b where
  off x hx i := by
    have hx₁ : x ∉ Ioo a c := fun h => hx ⟨h.1, h.2.trans hcb⟩
    have hx₂ : x ∉ Ioo c b := fun h => hx ⟨hac.trans h.1,h.2⟩
    rw [gain_append, h1.off x hx₁, h2.off x hx₂, add_zero]
  onBand x hx := by
    rcases lt_trichotomy x c with h|rfl|h
    · have hh : x ∉ Ioo c b := fun hx => h.asymm hx.1
      simp only [gain_append,h2.off x hh,add_zero]
      exact h1.onBand x ⟨hx.1,h⟩
    · left
      intro i
      rw [gain_append,h1.off x (by simp), h2.off x (by simp), add_zero]
    · have hh : x ∉ Ioo a c := fun hx => h.asymm hx.2
      simp only [gain_append,h1.off x hh,zero_add]
      exact h2.onBand x ⟨h,hx.2⟩
  errors i := by
    rw [area_append, ← intervalIntegral.integral_add_adjacent_intervals
      ((hg i).intervalIntegrable a c) ((hg i).intervalIntegrable c b)]
    linarith only [h1.errors i,h2.errors i]

lemma below_short (hab : a < b) (hg : ∀ i, Continuous (g i))
    (hε : ∀ x ∈ Icc a b, ∀ i, |g i x - g i a| < ε / 2) :
    ∃ q, Below q g ε a b := by
  refine ⟨fun i => [⟨a,b,hab,g i a - ε/2⟩],?_,?_,?_⟩
  · intro x hx i
    simp [gain,level,hx]
  · intro x hx
    right
    intro i
    simp only [gain,level,ite_eq_left hx,add_zero]
    linarith only [(abs_lt.mp (hε x (Ioo_subset_Icc_self hx) i)).1]
  · intro i
    have hh := intervalIntegral.integral_mono_on (μ := volume) hab.le
        ((hg i).intervalIntegrable a b)
        (continuous_const (y := g i a + ε/2) |>.intervalIntegrable a b)
        (fun x hx => by linarith only [(abs_lt.mp (hε x hx i)).2])
    rw [intervalIntegral.integral_const,smul_eq_mul] at hh
    refine hh.trans (le_of_eq ?_)
    simp only [area,add_zero]
    have hπ := Real.pi_pos
    field_simp
    ring

variable [Fintype ι]

omit [Fintype ι] in
theorem below_exists [Finite ι] (hab : a < b) (hg : ∀ i, Continuous (g i)) (hε : 0 < ε) :
    ∃ q, Below q g ε a b := by
  let _ := Fintype.ofFinite ι
  let G (x : ℝ) (i : ι) := g i x
  have hG : Continuous G := continuous_pi hg
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (s := Icc a b) hG.continuousOn) (ε/2) (half_pos hε)
  have sub (n : ℕ) (u v : ℝ) (hl : a ≤ u) (hr : v ≤ b) (huv : u < v)
      (hw : v-u < 2^n * δ) : ∃ q, Below q g ε u v := by
    induction n generalizing u v with
    | zero =>
      rw [pow_zero,one_mul] at hw
      apply below_short huv hg
      intro x hx i
      have hd : dist x u < δ := by
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
        exact (sub_le_sub hx.2 (le_refl u)).trans_lt hw
      have h := (dist_le_pi_dist (G x) (G u) i).trans_lt
        (hu x ⟨hl.trans hx.1,hx.2.trans hr⟩ u ⟨hl,huv.le.trans hr⟩ hd)
      rwa [Real.dist_eq] at h
    | succ n ih =>
      rw [pow_succ] at hw
      have hm : u < (u+v)/2 := by linarith
      have hn : (u+v)/2 < v := by linarith
      obtain ⟨q,hq⟩ := ih u _ hl (hn.le.trans hr) hm (by linarith)
      obtain ⟨r,hr'⟩ := ih _ v (hl.trans hm.le) hr hn (by linarith)
      exact ⟨_,hq.join hr' hm hn hg⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((b-a)/δ) (show (1:ℝ)<2 by norm_num)
  exact sub n a b le_rfl le_rfl hab ((div_lt_iff₀ hδ).mp hn)

/-- Dual bound for arbitrary continuous logarithmic gains on a compact band.
The gains have no endpoint conditions. -/
theorem support_continuous {f : ι → ℂ → ℂ} {p : ι → ℝ} {E : ℝ}
    (R : Readout f p E) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hab : a < b) (hg : ∀ i, Continuous (g i))
    (hall : ∀ x : ℝ, ∑ i, ‖f i (edge x)‖ ≤ 1)
    (hin : ∀ x ∈ Ioo a b, ∑ i, Real.exp (g i x) * ‖f i (edge x)‖ ≤ 1) :
    (∫ x in a..b, ∑ i, g i x * p i) ≤ π * E := by
  have h : ∀ ε > 0, ∑ i, (∫ x in a..b, g i x) * p i ≤ π * E + ε * (b-a) := by
    intro ε hε
    obtain ⟨q,hq⟩ := below_exists hab hg hε
    have ub : ∀ x : ℝ, ∑ i, Real.exp (gain (q i) x) * ‖f i (edge x)‖ ≤ 1 := by
      intro x
      have h0 (hz : ∀ i, gain (q i) x = 0) :
          ∑ i, Real.exp (gain (q i) x) * ‖f i (edge x)‖ ≤ 1 := by
        simpa [hz] using hall x
      by_cases hx : x ∈ Ioo a b
      · rcases hq.onBand x hx with hx0|hxg
        · exact h0 hx0
        refine le_trans (Finset.sum_le_sum ?_) (hin x hx)
        intro i _
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hxg i)) (norm_nonneg _)
      · exact h0 (hq.off x hx)
    calc
      _ ≤ ∑ i, (π * area (q i) + ε * (b-a)) * p i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hq.errors i) (hp i)
      _ = π * (∑ i, area (q i) * p i) + ε * (b-a) := by
        simp_rw [add_mul,mul_assoc π]
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hp1,mul_one]
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (support R q ub) Real.pi_pos.le) _
  have hc : Continuous (fun ε : ℝ => π * E + ε * (b-a)) := by fun_prop
  have hl := ge_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (eventually_mem_nhdsWithin.mono (fun ε hε => h ε hε))
  rw [intervalIntegral.integral_finsetSum (f := fun i x => g i x * p i)
    (fun i _ => ((hg i).mul continuous_const).intervalIntegrable a b)]
  simpa only [zero_mul,add_zero,intervalIntegral.integral_mul_const] using hl

end QuantumLearning.Band
end

end Papers.quantum_learning_and_measurement
