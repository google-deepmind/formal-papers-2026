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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionAdaptive
public import Papers.quantum_learning_and_measurement.ReceiverDecisionFamilyReceiver

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# False alarms and misses in a single exposure (S41)

The false alarm bound applies on the entire background space. The same
exposure settings realize the curve for every bound, including zero.
-/

open Set
open scoped Real
noncomputable section
namespace QuantumLearning.Receiver.Decision.Tradeoff

private def angle (a : ℝ) := Real.arcsin (Real.sqrt a)

/-- Greatest guaranteed detection probability at false alarm probability at most a. -/
def power (D a : ℝ) := Real.sin (min (π/2) (Real.arcsin (Real.sqrt a) + D)) ^ 2

private theorem angle_range' (p : ℝ) : angle p ∈ Icc (0:ℝ) (π/2) :=
  ⟨Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _),Real.arcsin_le_pi_div_two _⟩

private theorem sine {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    Real.sin (angle p) = Real.sqrt p := by
  apply Real.sin_arcsin (by linarith [Real.sqrt_nonneg p])
  exact (Real.sqrt_le_sqrt hp.2).trans_eq Real.sqrt_one

private theorem probability {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    Real.sin (angle p)^2 = p := by rw [sine hp,Real.sq_sqrt hp.1]

private theorem coordinate {p : Bool → ℝ} (hp : Law p) :
    Real.cos (angle (p true)) = Real.sqrt (p false) := by
  have ht := hp.2
  rw [Fintype.sum_bool] at ht
  have h := angle_range' (p true)
  have hc := Real.cos_nonneg_of_mem_Icc (x := angle (p true))
    ⟨by linarith [h.1,Real.pi_pos],h.2⟩
  apply (sq_eq_sq₀ hc (Real.sqrt_nonneg _)).mp
  rw [Real.cos_sq',probability ⟨hp.1 true,hp.le_one true⟩,Real.sq_sqrt (hp.1 false)]
  linarith only [ht]

private theorem fidelity {p q : Bool → ℝ} (hp : Law p) (hq : Law q) :
    affinity p q = Real.cos (angle (q true) - angle (p true)) := by
  rw [affinity,Fintype.sum_bool,Real.cos_sub,coordinate hp,coordinate hq,
    sine ⟨hp.1 true,hp.le_one true⟩,sine ⟨hq.1 true,hq.le_one true⟩]
  ring

private theorem angle_bound' {p q : Bool → ℝ} (hp : Law p) (hq : Law q) {D : ℝ}
    (hD : D ∈ Icc (0 : ℝ) (π / 2)) (hf : Real.cos D ≤ affinity p q) :
    angle (q true) ≤ angle (p true) + D := by
  have hl := (angle_range' (p true)).1
  have hu := (angle_range' (q true)).2
  rcases le_total (angle (q true)) (angle (p true)) with h|h
  · exact h.trans (le_add_of_nonneg_right hD.1)
  rw [fidelity hp hq] at hf
  have ht := Real.arccos_le_arccos hf
  rw [Real.arccos_cos (sub_nonneg.mpr h) (by linarith [Real.pi_pos]),
    Real.arccos_cos hD.1 (by linarith [hD.2,Real.pi_pos])] at ht
  linarith only [ht]

private def caps (a b : ℝ) : Set (Pair Bool) :=
  {p | p.1 true ≤ a ∧ b ≤ p.2 true}

private theorem caps_convex (a b : ℝ) : Convex ℝ (caps a b) := by
  intro q hq p hp c d hc hd ht
  change q.1 true ≤ a ∧ b ≤ q.2 true at hq
  change p.1 true ≤ a ∧ b ≤ p.2 true at hp
  change c*q.1 true + d*p.1 true ≤ a ∧ b ≤ c*q.2 true + d*p.2 true
  constructor
  · exact (add_le_add (mul_le_mul_of_nonneg_left hq.1 hc)
      (mul_le_mul_of_nonneg_left hp.1 hd)).trans_eq (by rw [← add_mul,ht,one_mul])
  · exact (show b = c*b+d*b by rw [← add_mul,ht,one_mul]).trans_le
      (add_le_add (mul_le_mul_of_nonneg_left hq.2 hc) (mul_le_mul_of_nonneg_left hp.2 hd))

private theorem caps_closed (a b : ℝ) : IsClosed (caps a b) := by
  change IsClosed ({p : Pair Bool | p.1 true ≤ a} ∩ {p | b ≤ p.2 true})
  exact (isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_le continuous_const (by fun_prop))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A uniform false alarm cap bounds every guaranteed detection rate. -/
theorem upper (e : E) (N : Submodule ℝ E) {a b : ℝ} (R : Sensor E Bool)
    (h : ∀ x ∈ N, R.law x true ≤ a ∧ b ≤ R.law (x + e) true) :
    b ≤ power (separation e N) a := by
  obtain ⟨p,hp,hv,hf⟩ := common_background (R := R) (e := e) (N := N)
    (caps_convex a b) (caps_closed a b) h
  have ha : angle (p.1 true) ≤ angle a :=
    Real.arcsin_le_arcsin (Real.sqrt_le_sqrt hp.1)
  have ht := angle_bound' hv.1 hv.2 (angle_range e N) hf
  obtain ⟨h₀,h₁⟩ := angle_range' (p.2 true)
  have h₂ := le_min h₁ (ht.trans (add_le_add_left ha _))
  refine hp.2.trans ?_
  rw [← probability (p := p.2 true) ⟨hv.2.1 true,hv.2.le_one true⟩]
  exact pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi h₀ (by linarith [Real.pi_pos]))
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (min_le_left _ _) h₂) 2



/-- The best detection rate with no false alarms. -/
theorem zero_false_alarm (e : E) (N : Submodule ℝ E) :
    power (separation e N) 0 = Real.sin (separation e N)^2 := by
  rw [power,Real.sqrt_zero,Real.arcsin_zero, zero_add,min_eq_right (angle_range e N).2]

/-- The cheapest false alarm budget allowing certain detection. -/
theorem certain_iff (e : E) (N : Submodule ℝ E) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    power (separation e N) a = 1 ↔ Real.cos (separation e N)^2 ≤ a := by
  let D := separation e N
  obtain ⟨hd,hd'⟩ := angle_range e N
  have h₀ := (angle_range' a).1
  have h₁ := (angle_range' a).2
  have h₂ : 0 ≤ π/2-D := sub_nonneg.mpr hd'
  have h₃ : π/2-D ≤ π/2 := sub_le_self _ hd
  have h₄ : 0 ≤ min (π/2) (angle a + D) := le_min (by positivity) (add_nonneg h₀ hd)
  have inj {x y : ℝ} (hx : x ∈ Icc (0:ℝ) (π/2)) (hy : y ∈ Icc (0:ℝ) (π/2))
      (h : Real.sin x ^ 2 ≤ Real.sin y ^ 2) : x ≤ y := by
    have hle := le_of_sq_le_sq h (Real.sin_nonneg_of_nonneg_of_le_pi hy.1
      (by linarith [hy.2,Real.pi_pos]))
    exact (Real.strictMonoOn_sin.le_iff_le
      ⟨by linarith [hx.1,Real.pi_pos],hx.2⟩ ⟨by linarith [hy.1,Real.pi_pos],hy.2⟩).mp hle
  change Real.sin (min (π/2) (angle a + D)) ^ 2 = 1 ↔ Real.cos D ^ 2 ≤ a
  constructor
  · intro h
    have hle : π/2 ≤ min (π/2) (angle a + D) := by
      apply inj ⟨by positivity,le_rfl⟩ ⟨h₄,min_le_left _ _⟩
      rw [h,Real.sin_pi_div_two,one_pow]
    have hh : π/2-D ≤ angle a := sub_le_iff_le_add.mpr (hle.trans (min_le_right _ _))
    simpa only [Real.sin_pi_div_two_sub,probability ha] using Family.rise h₂ hh h₁
  · intro h
    have hh : π/2-D ≤ angle a := by
      apply inj ⟨h₂,h₃⟩ ⟨h₀,h₁⟩
      rw [Real.sin_pi_div_two_sub,probability ha]
      exact h
    rw [min_eq_left (sub_le_iff_le_add.mp hh),Real.sin_pi_div_two,one_pow]

variable {ι : Type*} [Fintype ι]

private theorem phase_add (u : ι → ℂ) (x y : Tape ι) :
    phaseSum u (x+y) = phaseSum u x + phaseSum u y := by
  unfold phaseSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact (quadLinear (u i)).map_add (x i) (y i)

/-- A single schedule of opposite configurations works for all false alarm caps.
Only the final basis is changed. The upper bound allows intermediate records. -/
theorem single_schedule (e : Tape ι) (N : Submodule ℝ (Tape ι)) :
    ∃ (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1),
      (∀ x ∈ N, phaseSum u x = 0) ∧ phaseSum u e = separation e N ∧
      (∀ (A : Type) [Fintype A] (G : Set (Pair A)), Convex ℝ G → IsClosed G →
        (Confined.adaptive.{0,0} e N G ↔ ∃ M : Readout A, meets (tideReading hu M) e N G)) ∧
      ∀ a ∈ Icc (0:ℝ) 1, ∃ θ : ℝ,
        (∀ x ∈ N, (tideReading hu (Family.rotate θ)).law x true ≤ a ∧
          (tideReading hu (Family.rotate θ)).law (x+e) true = power (separation e N) a) ∧
        (∀ b : ℝ, (∃ R : Sensor (Tape ι) Bool,
          ∀ x ∈ N, R.law x true ≤ a ∧ b ≤ R.law (x+e) true) ↔
            b ≤ power (separation e N) a) := by
  obtain ⟨u,hu,hn,he,h⟩ := Confined.adaptive_schedule.{0} e N
  refine ⟨u,hu,hn,he,fun A _ G hc hg => (h A G hc hg).1,fun a ha => ?_⟩
  let D := separation e N
  let θ := min (π/2-D) (angle a)
  have ht : 0 ≤ θ := le_min (sub_nonneg.mpr (angle_range e N).2) (angle_range' a).1
  have hit : θ + D = min (π/2) (angle a + D) := by
    rw [show θ = min (π/2-D) (angle a) from rfl,← min_add_add_right,sub_add_cancel]
  have hnull := (Family.rise ht (min_le_right _ _) (angle_range' a).2).trans_eq
    (probability ha)
  let R := tideReading hu (Family.rotate θ)
  have hr : ∀ x ∈ N, R.law x true ≤ a ∧ R.law (x+e) true = power D a := by
    intro x hx
    unfold R
    rw [Family.at_phase,Family.at_phase,Family.positive_probability,Family.positive_probability,
      phase_add,hn x hx,he,zero_add,add_zero]
    exact ⟨hnull,congrArg (fun t => Real.sin t ^ 2) hit⟩
  refine ⟨θ,hr,fun b => ⟨?_,?_⟩⟩
  · exact fun ⟨S,hS⟩ => upper e N S hS
  · exact fun hb => ⟨R,fun x hx => ⟨(hr x hx).1,hb.trans_eq (hr x hx).2.symm⟩⟩

end QuantumLearning.Receiver.Decision.Tradeoff
end

end Papers.quantum_learning_and_measurement
