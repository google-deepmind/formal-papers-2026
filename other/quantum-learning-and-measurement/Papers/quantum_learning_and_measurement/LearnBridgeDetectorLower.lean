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

public import Papers.quantum_learning_and_measurement.LearnBridgeUnrestrictedDetector

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Necessary prices directly from successful prediction with a physical noisy detector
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

namespace Visible
open Packing

open scoped Classical in
theorem detector_lower (hm : 0 < M) (hg : 0 < G) (hs : 0 < s) (hp : 1 / 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ (B : BinaryDevice) (j N : ℕ) (ι : Type) [Fintype ι] (i : ι),
        Fits i M s G (some B) ε p (j+1) N →
          darkPrice s ε B.ρ (j+1) ≤ C * (B.κ * N) := by
  obtain ⟨C,hc,h⟩ := dark_lower hm hg hs hp
  exact ⟨C,hc,h.mono fun ε hε B j N ι _ i hf => hε B j N ι i hf.restrict⟩

open scoped Classical in
theorem full_lower (hm : 0 < M) (hg : 0 < G) (hs : 0 < s) (hp : 1 / 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ (B : BinaryDevice) (j N : ℕ) (ι : Type) [Fintype ι] (i : ι),
        Fits i M s G (some B) ε p j N →
          ε^(-(2:ℝ))/B.κ + ε^(-(1+1/s))/B.κ +
            B.b/B.κ^2 * ε^(-(2+1/s)) ≤ C * N := by
  obtain ⟨C,hc,h⟩ := detector_lower hm hg hs hp
  refine ⟨C,hc,?_⟩
  filter_upwards [h,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds zero_lt_one)] with ε hε he he'
  intro B j N ι _ i hf
  have hu : Fits i M s G (some B) ε p (j+1) N := by
    obtain ⟨K,P,hp⟩ := hf
    exact ⟨K,.cap (Nat.le_succ j) le_rfl P,hp⟩
  have hl := ((full_free s B.rho_nonneg he).1.trans
    (free_finite hs B.rho_nonneg he he' (j+1))).trans (hε B j N ι i hu)
  rw [fullPrice_eq s he,BinaryDevice.ρ] at hl
  have hk := B.contrast
  rw [← mul_le_mul_iff_left₀ hk]
  refine le_trans ?_ (hl.trans_eq (by ring))
  apply le_of_eq
  field_simp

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
  have hh := price_le hJ hf.restrict hp
  simp only [access,mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _))


end Visible
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
