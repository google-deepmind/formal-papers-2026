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

public import Papers.quantum_learning_and_measurement.LearnBridgeArchiveTesting

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform Gaussian calibration cost with measurable detector records
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

open Info ProductTest
variable {N k batches : ℕ} {p q δ ε : ℝ} {O : Type}

variable {d : Option BinaryDevice} {B : BinaryDevice}
  {f : I → O → ℝ} {K : Line → I → ℝ}

open Bands Spectrum Wick

open Wick.Readout
variable {i : ι} {z z' : Line}
variable {J : ℕ} {T : Tuning M G} {c : ℝ}

namespace Archive
open Packing Wick.Readout.Plan

section

variable (h : Packing T s ε J) (hf : Reports i M s G ε p N) (hp : 1 / 2 < p)
include h hf hp

open scoped Classical in
theorem known : low M s ≤ shiftFactor T p * (N * access none) * ε^2 := by
  have h₁ := low_pos h.mass s
  have h₂ := mul_pos (multiplier_pos T) h.accuracy
  refine hf.known T hp zero_lt_one h₁ ⟨h₁.le,?_⟩ ⟨(add_pos h₁ h₂).le,?_⟩ h.accuracy
  · exact (low_exact M s).trans_le (half_le_self h.mass.le)
  change (low M s + multiplier T * ε) * profile s (freq 1) ≤ M
  rw [add_mul,low_exact]
  linarith [h.first]

open scoped Classical in
theorem estimation : 1/ε^2 ≤ knownCost T s p * (N * access none) := by
  have h₁ := h.accuracy
  have h₂ := low_pos h.mass s
  have hh := known h hf hp
  unfold knownCost
  field_simp
  linarith

open scoped Classical in
theorem scan : extent s ε / ε ≤ searchCost T s p * (N * access none) := by
  have hh := hf.weak T hp.le h.mass.le (grid_located J) h.lines h.accuracy le_rfl h.unit
  rw [Fintype.card_fin] at hh
  have hδ : 0 < 2*p-1 := by linarith
  have h₁ := h.accuracy
  have h₂ := spacing_pos T s
  unfold searchCost
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h.size (sq_nonneg (2*p-1)),
    mul_le_mul_of_nonneg_left hh h₂.le]

open scoped Classical in
theorem price_le : Bands.price s ε ≤ basic T s p * (N * access none) := by
  have hn := mul_nonneg (Nat.cast_nonneg N) (access_pos none).le
  rw [Bands.price,show ε^(-(1+1/s)) = extent s ε / ε by
    rw [extent,← Real.rpow_sub_one h.accuracy.ne']; ring_nf]
  unfold basic
  rw [add_mul]
  exact max_le ((estimation h hf hp).trans (le_add_of_nonneg_right
    (mul_nonneg (searchCost_nonneg _ _ _) hn)))
    ((scan h hf hp).trans (le_add_of_nonneg_left
      (mul_nonneg (knownCost_nonneg T h.mass _ _) hn)))

end

open scoped Classical in
theorem gaussian_lower (hm : 0 < M) (hg : 0 < G) (hs : 0 < s) (hp : 1 / 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ (ι : Type) [Fintype ι] (i : ι) (N : ℕ), Reports i M s G ε p N →
        Bands.price s ε ≤ C * N := by
  let U := Tuning.fixed M hg
  refine ⟨basic U s p + 1,add_pos_of_nonneg_of_pos
    (basic_nonneg _ hm _ _) zero_lt_one,?_⟩
  filter_upwards [packing_exists U hm hs] with ε h
  obtain ⟨J,hJ⟩ := h
  intro ι _ i N hf
  have hh := price_le hJ hf hp
  simp only [access,mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _))

open scoped Classical in
theorem gaussian_minimax (ι : Type) [Fintype ι] [Nonempty ι]
    (hm : 0 < M) (hg : 0 < G) (hs : 0 < s) (hp : 1 / 2 < p) (hp' : p < 1) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      (∃ N : ℕ, (N:ℝ) ≤ C * Bands.price s ε ∧
        Achieves (Tuning.fixed M hg) ι s ε (1-p) N) ∧
      (∀ (i : ι) (N : ℕ), Reports i M s G ε p N →
        Bands.price s ε ≤ D * N) := by
  obtain ⟨C,hC,hU⟩ := gaussian_rate ι hm.le hg hs (sub_pos.mpr hp')
  obtain ⟨D,hD,hL⟩ := gaussian_lower hm hg hs hp
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [hL,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds zero_lt_one)] with ε h he he'
  exact ⟨hU ε he he',fun i N hf => h ι i N hf⟩


end Archive
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
