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

public import Papers.quantum_learning_and_measurement.LearnBridgeModeNets

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Equivalence of uniform tail decay, local spectral escape and frequency covers
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}
variable {X : Type*} {P : X → Spectrum ι M} {a b d ε : ℝ}

open Spectrum
variable {p : ℕ} {U V : Spectrum ι M}

open QuantumLearning.Stationary.Dual Calibration

theorem tails_finite (P : X → Spectrum ι M) (S : Finset X) (he : 0 < ε) :
    ∃ T : Finset ℤ, ∀ n ∉ T, ∀ y ∈ S, (P y).power n ≤ ε := by
  have hh : ∀ᶠ n in cofinite, ∀ y ∈ S, (P y).power n < ε :=
    (eventually_all_finset S).mpr fun y _ =>
      (P y).power_total.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds he)
  have hf := eventually_cofinite.mp hh
  refine ⟨hf.toFinset,fun n hn y hy => ?_⟩
  have h : ∀ y ∈ S, (P y).power n < ε := by
    by_contra hh'
    exact hn (hf.mem_toFinset.mpr hh')
  exact (h y hy).le

theorem power_tail_of_approx
    (h : ∀ ε : ℝ, 0 < ε → ∃ S : Finset X, ∀ x, ∃ y ∈ S, ∀ n,
      (P x).power n ≤ (P y).power n + ε) : PowerTail P := by
  intro ε he
  obtain ⟨S,hS⟩ := h _ (half_pos he)
  obtain ⟨T,hT⟩ := tails_finite P S (half_pos he)
  refine ⟨T,fun n hn x => ?_⟩
  obtain ⟨y,hy,hxy⟩ := hS x
  exact (hxy n).trans ((add_le_add (hT n hn y hy) le_rfl).trans_eq (add_halves _))

theorem ModeCovered.power (h : ModeCovered P p) (hp : 1 ≤ p) : PowerTail P := by
  apply power_tail_of_approx
  intro ε he
  let d := ε/(Fintype.card ι+1 : ℝ)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨S,hS⟩ := h _ hd
  refine ⟨S,fun x => ?_⟩
  obtain ⟨y,hy,hxy⟩ := hS x
  refine ⟨y,hy,fun n => (hxy.power hp hd.le n).trans (add_le_add le_rfl ?_)⟩
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq
    (mul_div_cancel₀ _ (by positivity))

theorem escape_covered (P : X → Spectrum ι M) (ha : 0 < a) (hp : 2 ≤ p) :
    Escape P a ↔ ModeCovered P p := by
  rw [escape_modes P ha]
  exact ⟨fun h => h.covered hp,fun h => h.power (by omega)⟩

theorem covered_of_escape {D : X → X → ℝ} (h : Escape P a) (ha : 0 < a) (hp : 2 ≤ p)
    (hcont : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y, (P x).Close (P y) p δ → D x y ≤ ε) :
    Covered D := by
  intro ε he
  obtain ⟨δ,hd,hh⟩ := hcont _ he
  obtain ⟨S,hS⟩ := (escape_covered P ha hp).mp h _ hd
  refine ⟨S,fun x => ?_⟩
  obtain ⟨y,hy,hxy⟩ := hS x
  exact ⟨y,hy,hh _ _ hxy⟩

theorem escape_of_covered {D : X → X → ℝ} (ha : 0 < a) (h : Covered D)
    (hcont : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y, D x y ≤ δ →
      ∀ n, (P x).power n ≤ (P y).power n + ε) : Escape P a := by
  apply (escape_modes P ha).mpr
  apply power_tail_of_approx
  intro ε he
  obtain ⟨δ,hd,hh⟩ := hcont _ he
  obtain ⟨S,hS⟩ := h _ hd
  refine ⟨S,fun x => ?_⟩
  obtain ⟨y,hy,hxy⟩ := hS x
  exact ⟨y,hy,hh _ _ hxy⟩


end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
