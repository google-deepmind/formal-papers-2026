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

public import Papers.quantum_learning_and_measurement.PulseCayley

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Disk-coordinate rational isometry theorem

The pole list and initial isometry are constructed from a common polynomial
denominator nonzero on the closed disk. The formula extends across the
entire disk, with the same rational identity everywhere off the poles.
-/

noncomputable section
namespace QuantumLearning.Pulse
open Polynomial Filter Topology
open Complex (I)
open scoped InnerProductSpace

/-- `unchart` is given by `I * κ * (z + 1) / (z - 1)`. -/
def unchart (κ : ℝ) (z : ℂ) : ℂ := I * κ * (z + 1) / (z - 1)

lemma unchart_ne {κ : ℝ} (hκ : 0 < κ) {z : ℂ} (hz : z ≠ 1) :
    unchart κ z - I * κ ≠ 0 := by
  have hn := sub_ne_zero.mpr hz
  have he : unchart κ z - I * κ = 2 * I * κ / (z - 1) := by
    rw [unchart]
    field_simp
    ring
  rw [he]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hκ.ne')) hn

lemma chart_unchart {κ : ℝ} (hκ : 0 < κ) {z : ℂ} (hz : z ≠ 1) :
    chart κ (unchart κ z) = z := by
  rw [chart, div_eq_iff (unchart_ne hκ hz), unchart]
  have hn := sub_ne_zero.mpr hz
  field_simp
  ring

lemma diskPhase_unchart (κ : ℝ) (a : Pole) {z : ℂ} (hz : z ≠ 1) :
    diskPhase κ a z = allpass a (unchart κ z) := by
  have hn := sub_ne_zero.mpr hz
  have h (w : ℂ) : unchart κ z - w = (I * κ * (z + 1) - w * (z - 1)) / (z - 1) := by
    rw [unchart]
    field_simp
  rw [allpass, h, h, div_div_div_cancel_right₀ hn]
  rfl

variable {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]

lemma diskRun_unchart (κ : ℝ) (p : Train E) {z : ℂ} (hz : z ≠ 1) (v : E) :
    diskRun κ p z v = run p (unchart κ z) v := by
  induction p with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨a, K⟩ := b
    rw [diskRun, diskPhase_unchart _ _ hz, run, ih]

/-- The value and derivative of a rational isometry in the original disk
variable. No pole locations, residues or factorization data are supplied. -/
theorem factor_disk {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (Q : ℂ[X]) (V : ℂ → A → E)
    (hQ : Q.natDegree ≤ n) (hn : ∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0)
    (hV : ∀ i, PolyVec n (fun z => V z i))
    (hi : ∀ z : ℂ, ‖z‖ = 1 → ∀ i j : A,
      ⟪(Q.eval z)⁻¹ • V z i, (Q.eval z)⁻¹ • V z j⟫_ℂ = ⟪i, j⟫_ℂ) :
    ∃ (B : A →ₗᵢ[ℂ] E) (p : Train E), p.length = n ∧
      (∀ i, B i = (Q.eval 1)⁻¹ • V 1 i) ∧
      (∀ z : ℂ, Q.eval z ≠ 0 → ∀ i, (Q.eval z)⁻¹ • V z i = diskRun κ p z (B i)) ∧
      (∀ i, (energy p (B i) : ℂ) =
        2 * κ * ⟪B i, deriv (fun z => (Q.eval z)⁻¹ • V z i) 1⟫_ℂ) := by
  obtain ⟨c, l, _, hl, he⟩ := pullPoly_denominator hκ hQ hn
  choose u hu eu using fun i => (hV i).pull κ
  let W := fun y i => c⁻¹ • u i y
  have hw (i) : PolyVec l.length (fun z => W z i) := by rw [hl]; exact (hu i).scale _
  have eq (y : ℂ) (hy : y - I * κ ≠ 0) :
      c * (denominator l).eval y = (y - I * κ) ^ n * Q.eval (chart κ y) := by
    rw [← pullPoly_eval hQ hy, he, eval_mul, eval_C]
  have e (y : ℂ) (hy : y - I * κ ≠ 0) (i : A) :
      ((denominator l).eval y)⁻¹ • W y i = (Q.eval (chart κ y))⁻¹ • V (chart κ y) i := by
    unfold W
    rw [eu i y hy, smul_smul, ← mul_inv_rev, eq y hy, mul_inv_rev, smul_smul,
      mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hy), mul_one]
  have hd (x : ℝ) (i j : A) :
      ⟪((denominator l).eval (x : ℂ))⁻¹ • W x i,
        ((denominator l).eval (x : ℂ))⁻¹ • W x j⟫_ℂ = ⟪i,j⟫_ℂ := by
    rw [e _ (denom_ne hκ x), e _ (denom_ne hκ x)]
    exact hi _ (chart_real_norm hκ x) i j
  obtain ⟨B, p, hpl, hp⟩ := factor_isometry l W hw hd
  have h (z : ℂ) (hz : z ≠ 1) (hq : Q.eval z ≠ 0) (i : A) :
      (Q.eval z)⁻¹ • V z i = diskRun κ p z (B i) := by
    have hne := unchart_ne hκ hz
    have hd' : (denominator l).eval (unchart κ z) ≠ 0 := by
      have hh := eq _ hne
      rw [chart_unchart hκ hz] at hh
      exact right_ne_zero_of_mul (by rw [hh]; exact mul_ne_zero (pow_ne_zero n hne) hq :
        c * (denominator l).eval (unchart κ z) ≠ 0)
    have hh := hp _ hd' i
    rwa [e _ hne, chart_unchart hκ hz, ← diskRun_unchart κ p hz] at hh
  have hn1 := hn 1 (by simp)
  have hne : ∀ᶠ z in 𝓝 (1 : ℂ), Q.eval z ≠ 0 := Q.continuous.continuousAt.eventually_ne hn1
  have hb (i) : B i = (Q.eval 1)⁻¹ • V 1 i := by
    have h₁ := (diskRun_deriv hκ p (B i)).continuousAt
    have h₂ := (Q.continuous.continuousAt.inv₀ hn1).smul (hV i).continuous.continuousAt
    rw [← diskRun_one hκ p (B i)]
    refine tendsto_nhds_unique_of_eventuallyEq
      (h₁.continuousWithinAt (s := {(1 : ℂ)}ᶜ)).tendsto
      (h₂.continuousWithinAt (s := {(1 : ℂ)}ᶜ)).tendsto ?_
    filter_upwards [self_mem_nhdsWithin, hne.filter_mono nhdsWithin_le_nhds] with z hz hq
    exact (h z hz hq i).symm
  have H (z : ℂ) (hq : Q.eval z ≠ 0) (i : A) :
      (Q.eval z)⁻¹ • V z i = diskRun κ p z (B i) := by
    by_cases hz : z = 1
    · rw [hz, diskRun_one hκ, hb]
    · exact h z hz hq i
  refine ⟨B, p, by simpa [hl] using congrArg List.length hpl, hb, H, fun i => ?_⟩
  have hev : (fun z => (Q.eval z)⁻¹ • V z i) =ᶠ[𝓝 1] (fun z => diskRun κ p z (B i)) :=
    hne.mono fun z hz => H z hz i
  rw [hev.deriv_eq, disk_cost hκ, diskRun_one hκ]

end QuantumLearning.Pulse

end

end Papers.quantum_learning_and_measurement
