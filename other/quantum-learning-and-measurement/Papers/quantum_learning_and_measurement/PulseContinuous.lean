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

public import Papers.quantum_learning_and_measurement.PulseApproxLaw
public import Papers.quantum_learning_and_measurement.BandClosure
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Continuous finite-outcome synthesis at the extended entropy cost

All frequencies and outcomes use the same reference and the same train
at each approximation stage. The entropy is precisely Band.entropy from
the converse, including the value infinity. We use the lower semicontinuity
there to prove convergence of costs, including divergence to infinity.
-/

noncomputable section
namespace QuantumLearning.Pulse
open Filter Topology Real MeasureTheory
open QuantumLearning.Band

variable {ι : Type*} [Fintype ι] {p : ι → ℝ} {q : ι → ℝ → ℝ}

/-- `trainLaw` is given by `readout (run u x b) j`. -/
def trainLaw (u : Train (EuclideanSpace ℂ ι)) (b : EuclideanSpace ℂ ι) (j : ι) (x : ℝ) : ℝ :=
  readout (run u x b) j

/-- `entropyMass` is given by `∫⁻ x : ℝ, Band.entropy p (fun j => q j x)`. -/
def entropyMass (p : ι → ℝ) (q : ι → ℝ → ℝ) : ENNReal :=
  ∫⁻ x : ℝ, Band.entropy p (fun j => q j x)

/-- `targetCost` is given by `entropyMass p q / ENNReal.ofReal (2 * π)`. -/
def targetCost (p : ι → ℝ) (q : ι → ℝ → ℝ) : ENNReal :=
  entropyMass p q / ENNReal.ofReal (2 * π)

theorem entropyMass_eq (L : Laws p q)
    (hs : ∀ᵐ x : ℝ, ∀ j, 0 < p j → 0 < q j x)
    (hi : Integrable (fun x => relativeEntropy p (fun j => q j x))) :
    entropyMass p q = ENNReal.ofReal (∫ x : ℝ, relativeEntropy p (fun j => q j x)) := by
  have hn : 0 ≤ᵐ[volume] (fun x => relativeEntropy p (fun j => q j x)) :=
    hs.mono fun x hx => relativeEntropy_nonneg ⟨L.p0, L.p1⟩ ⟨fun j => L.q0 j x, L.q1 x⟩ hx
  rw [entropyMass, ofReal_integral_eq_lintegral_ofReal hi hn]
  exact lintegral_congr_ae (hs.mono fun x hx => entropy_standard L x hx)

lemma weight_integral {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ x : ℝ, ENNReal.ofReal (t * weight x)) = ENNReal.ofReal (t * π) := by
  have hi : Integrable weight := by
    unfold weight
    simpa only [one_div] using integrable_inv_one_add_sq
  have he : (∫ x : ℝ, weight x) = π := by simp [weight, one_div]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul t)
    (Eventually.of_forall fun x => mul_nonneg ht (weight_pos x).le),
    integral_const_mul, he]

lemma entropyMass_upper {v : ι → ℝ → ℝ} {t : ℝ} (L : Laws p q) (M : Laws p v)
    (ht : 0 ≤ t) (hs : ∀ x j, 0 < p j → 0 < v j x)
    (h : ∀ x, (∀ j, 0 < p j → 0 < q j x) →
      relativeEntropy p (fun j => v j x) ≤ relativeEntropy p (fun j => q j x) + t * weight x) :
    entropyMass p v ≤ entropyMass p q + ENNReal.ofReal (t * π) := by
  unfold entropyMass
  rw [← weight_integral ht, ← lintegral_add_left (entropy_measurable L)]
  apply lintegral_mono
  intro x
  dsimp only
  by_cases hx : ∀ j, 0 < p j → 0 < q j x
  · rw [entropy_standard M x (hs x), entropy_standard L x hx]
    exact (ENNReal.ofReal_le_ofReal (h x hx)).trans ENNReal.ofReal_add_le
  · push Not at hx
    obtain ⟨j, hj, hk⟩ := hx
    rw [entropy_singular p (fun i => q i x) j hj (le_antisymm hk (L.q0 j x)), top_add]
    exact le_top

/-- A quantitative one-stage bound. The realized train itself saturates
the extended logarithmic integral for its response. -/
theorem approximate_train (L : Laws p q)
    (haxis : ∀ j, Tendsto (q j) (cocompact ℝ) (𝓝 (p j)))
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ (b : EuclideanSpace ℂ ι) (u : Train (EuclideanSpace ℂ ι)),
      ‖b‖ ^ 2 = 1 ∧ readout b = p ∧ Laws p (trainLaw u b) ∧
      (∀ j x, |trainLaw u b j x - q j x| ≤ 2 * t) ∧
      entropyMass p (trainLaw u b) = ENNReal.ofReal (2 * π * energy u b) ∧
      entropyMass p (trainLaw u b) ≤ entropyMass p q + ENNReal.ofReal (t * π) := by
  have hp : IsLaw p := ⟨L.p0, L.p1⟩
  have hq (x) : IsLaw (fun j => q j x) := ⟨fun j => L.q0 j x, L.q1 x⟩
  obtain ⟨v, hv, hc, hsyn, herr, hpos, hup⟩ :=
    approximate_law (q := fun x j => q j x) hp hq L.cont haxis ht ht1
  obtain ⟨b, u, hb, hr, he, hs, hi, hval⟩ := hsyn
  have heq : trainLaw u b = fun j x => v x j :=
    funext fun j => funext fun x => congrFun (he x) j
  have M : Laws p (fun j x => v x j) :=
    ⟨L.p0, L.p1, fun j x => (hv x).1 j, fun x => (hv x).2, hc⟩
  refine ⟨b, u, hb, hr, ?_⟩
  rw [heq]
  exact ⟨M, fun j x => herr x j, (entropyMass_eq M hs hi).trans (congrArg _ hval),
    entropyMass_upper L M ht.le hpos hup⟩

/-- Fatou plus pointwise lower semicontinuity, with no common lower floor. -/
theorem entropyMass_lsc {Q : ℕ → ι → ℝ → ℝ} (L : Laws p q) (M : ∀ n, Laws p (Q n))
    (h : ∀ j x, Tendsto (fun n => Q n j x) atTop (𝓝 (q j x))) :
    entropyMass p q ≤ liminf (fun n => entropyMass p (Q n)) atTop := by
  have ht (x) := Band.entropy_lsc (P := fun _ => p) (Q := fun n j => Q n j x)
    (fun _ => L.p0) (fun n j => (M n).q0 j x)
    (fun _ => tendsto_const_nhds) (fun j => h j x)
  exact (lintegral_mono ht).trans (lintegral_liminf_le (fun n => entropy_measurable (M n)))

lemma normalized_cost_tendsto {E : ℕ → ℝ}
    (h : Tendsto (fun n => ENNReal.ofReal (2 * π * E n)) atTop (𝓝 (entropyMass p q))) :
    Tendsto (fun n => ENNReal.ofReal (E n)) atTop (𝓝 (targetCost p q)) := by
  have hn : ENNReal.ofReal (2 * π) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  refine (ENNReal.Tendsto.div_const h (Or.inr hn)).congr' (Eventually.of_forall fun n => ?_)
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * π), mul_comm,
    ENNReal.mul_div_cancel_right hn ENNReal.ofReal_ne_top]

/-- Synthesis half of the bandwidth theorem for ideal cyclic pulses.
The limiting cost uses the same extended relative entropy as the converse,
and the reference outcome probabilities are exact at every stage. -/
theorem continuous_synthesis (L : Laws p q)
    (haxis : ∀ j, Tendsto (q j) (cocompact ℝ) (𝓝 (p j))) :
    ∃ (b : ℕ → EuclideanSpace ℂ ι) (u : ℕ → Train (EuclideanSpace ℂ ι)),
      (∀ n, ‖b n‖ ^ 2 = 1 ∧ readout (b n) = p ∧ Laws p (trainLaw (u n) (b n))) ∧
      TendstoUniformly (fun n (a : ι × ℝ) => trainLaw (u n) (b n) a.1 a.2)
        (fun a => q a.1 a.2) atTop ∧
      Tendsto (fun n => ENNReal.ofReal (energy (u n) (b n))) atTop (𝓝 (targetCost p q)) := by
  let t := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have ht (n) : 0 < t n := by unfold t; positivity
  have ht' (n) : t n ≤ 1 := by
    rw [show t n = 1 / ((n : ℝ) + 1) from rfl, div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose b u hb hr M herr he hu using fun n => approximate_train L haxis (ht n) (ht' n)
  have hunif : TendstoUniformly (fun n (a : ι × ℝ) => trainLaw (u n) (b n) a.1 a.2)
      (fun a => q a.1 a.2) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hh := hlim.const_mul 2
    rw [mul_zero] at hh
    filter_upwards [hh.eventually_lt_const hε] with n hn a
    rw [dist_comm, Real.dist_eq]
    exact (herr n a.1 a.2).trans_lt hn
  refine ⟨b, u, fun n => ⟨hb n, hr n, M n⟩, hunif, normalized_cost_tendsto ?_⟩
  have hlow := entropyMass_lsc L M (fun j x => hunif.tendsto_at (j, x))
  have hhigh := (ENNReal.tendsto_ofReal (hlim.mul_const π)).const_add (entropyMass p q)
  rw [zero_mul, ENNReal.ofReal_zero, add_zero] at hhigh
  simp_rw [← he]
  exact tendsto_of_le_liminf_of_limsup_le hlow
    ((limsup_le_limsup (Eventually.of_forall hu)).trans hhigh.limsup_eq.le)

end QuantumLearning.Pulse


end

end Papers.quantum_learning_and_measurement
