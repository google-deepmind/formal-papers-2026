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

public import Papers.quantum_learning_and_measurement.CombFactorWitness

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Simultaneous tester optimality for supplied outer factors

One sequence of rational dual tests suffices for every tester. We use
dominated convergence for the squared residual and prove the least-upper-
bound property directly, so no attainment assumption is required.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix MeasureTheory Real Filter
open scoped Matrix Topology ComplexOrder

variable {κ : ℝ} {I : Type} [Fintype I] [DecidableEq I]
    {P : Matrix I I (Polynomial ℂ)} {F : Matrix I I ℂ}

/-- The parameter runs over the strictly positive integers. -/
def trial (κ : ℝ) (P : Matrix I I (Polynomial ℂ)) (n : ℕ) : ℝ → Matrix I I ℂ :=
  pullback κ (certificate κ (n + 1) P)

theorem trial_admissible (hk : 0 < κ) (hp : Outer P) (n : ℕ) :
    Admissible (trial κ P n) :=
  (certificate_rational hk (by positivity : (0 : ℝ) < n + 1) hp).admissible hk

theorem residual_tendsto (hk : 0 < κ) (hp : Outer P) (hf : F.PosSemidef)
    (he : Integrable (fun x => weight F (value P (cayley κ x) - value P 1))) :
    Tendsto (fun n => ∫ x, residual κ F (value P) (value P 1) (trial κ P n) x)
      atTop (𝓝 0) := by
  let r := fun n => residual κ F (value P) (value P 1) (trial κ P n)
  let d := fun x => weight F (value P (cayley κ x) - value P 1)
  have hr : ∀ n, Integrable (r n) := by
    intro n
    exact (dual_identity hk hf (analytic_value P).transfer (value P 1) he
      (J := fun z => value P z * (value P z)ᴴ) (fun _ => rfl) (trial_admissible hk hp n)).1
  have heq (n : ℕ) (x : ℝ) : r n x = ‖1 - damping (n + 1) x‖^2 * d x :=
    certificate_residual hk _ _ F hp
  have ht : Tendsto (fun n => ∫ x, r n x) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence d
      (fun n => (hr n).aestronglyMeasurable) he ?_ ?_
    · intro n
      filter_upwards with x
      rw [Real.norm_of_nonneg (show 0 ≤ r n x from weight_nonneg hf _), heq]
      have hn := damping_le (by positivity : (0 : ℝ) < n + 1) x
      exact mul_le_of_le_one_left (weight_nonneg hf _) (pow_le_one₀ (norm_nonneg _) hn)
    · filter_upwards with x
      simp_rw [heq]
      simpa using (((damping_tendsto x).const_sub 1).norm.pow 2).mul_const (d x)
  simpa [r] using ht

theorem score_tendsto (hk : 0 < κ) (hp : Outer P) (hf : F.PosSemidef)
    (he : Integrable (fun x => weight F (value P (cayley κ x) - value P 1)))
    {J : ℂ → Matrix I I ℂ}
    (hj : ∀ x, value P (cayley κ x) * (value P (cayley κ x))ᴴ = J (cayley κ x)) :
    Tendsto (fun n => score κ F J (trial κ P n)) atTop
      (𝓝 (energy κ F (value P) (value P 1))) := by
  have h := ((residual_tendsto hk hp hf he).div_const (2 * π)).const_sub
    (energy κ F (value P) (value P 1))
  rw [zero_div, sub_zero] at h
  apply h.congr
  intro n
  exact (dual_identity hk hf (analytic_value P).transfer _ he hj
    (trial_admissible hk hp n)).2.symm

theorem outer_optimal (hk : 0 < κ) (hp : Outer P) (hf : F.PosSemidef)
    (he : Integrable (fun x => weight F (value P (cayley κ x) - value P 1)))
    {J : ℂ → Matrix I I ℂ}
    (hj : ∀ x, value P (cayley κ x) * (value P (cayley κ x))ᴴ = J (cayley κ x)) :
    IsLUB (dualValues κ F J) (energy κ F (value P) (value P 1)) := by
  refine ⟨converse hk hf (analytic_value P).transfer _ he hj, fun b hb => ?_⟩
  apply le_of_tendsto (score_tendsto hk hp hf he hj)
  exact Eventually.of_forall (fun n => hb ⟨trial κ P n, trial_admissible hk hp n, rfl⟩)

section Synthesis

variable {ps : List Port} {J : Response ps} {G : Register}

/-- Simultaneous synthesis, normalization, integral identity and dual
optimality, for every purified tester with arbitrary memory dimensions. -/
theorem Factors.optimal (f : Factors J) (h : J.Causal) (hk : 0 < κ) :
    f.synthesize.Inner ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      f.synthesize.amplitude z * (f.synthesize.amplitude z)ᴴ = J.top z) ∧
    ∀ {G : Register} (t : Tester ps G),
      t.cost κ f.synthesize = energy κ t.F (value f.top) (value f.top 1) ∧
      IsLUB (dualValues κ t.F J.top) (t.cost κ f.synthesize) ∧
      Tendsto (fun n => score κ t.F J.top (trial κ f.top n)) atTop
        (𝓝 (t.cost κ f.synthesize)) := by
  refine ⟨f.inner h, (f.realize h).2, ?_⟩
  intro G t
  have hn : ∀ z : ℂ, ‖z‖ = 1 → trace (t.F * value f.top z * (value f.top z)ᴴ) = 1 := by
    intro z hz
    rw [Matrix.mul_assoc, f.gram hz, t.normalized J h hz]
  have he := (energy_eq hk t.positive (analytic_value f.top) hn).1
  have hj := fun x => f.gram (cayley_norm hk x)
  rw [f.integral_cost h t hk]
  exact ⟨rfl, outer_optimal hk f.outer t.positive he hj,
    score_tendsto hk f.outer t.positive he hj⟩

/-- Direct comparison with any bounded analytic purification of the same
response. The competitor may have rectangular amplitude, unrelated memory
dimension and a different reference. -/
theorem Factors.minimal (f : Factors J) (h : J.Causal) (hk : 0 < κ)
    (t : Tester ps G) {R : Type} [Fintype R]
    {V : ℂ → Matrix (history ps) R ℂ} (hv : Transfer V) (L : Matrix (history ps) R ℂ)
    (he : Integrable (fun x => weight t.F (V (cayley κ x) - L)))
    (hj : ∀ x, V (cayley κ x) * (V (cayley κ x))ᴴ = J.top (cayley κ x)) :
    t.cost κ f.synthesize ≤ energy κ t.F V L :=
  ((f.optimal h hk).2.2 t).2.1.2 (converse hk t.positive hv L he hj)

end Synthesis
end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
