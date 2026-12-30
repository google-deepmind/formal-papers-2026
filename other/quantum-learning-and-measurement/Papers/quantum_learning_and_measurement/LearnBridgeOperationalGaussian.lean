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

public import Papers.quantum_learning_and_measurement.LearnBridgeDetectorLower

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Matching Gaussian lower and upper prices for the operational target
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
open Wick.Readout.Plan

open scoped Classical in
/-- `Achieved` has type `Prop` in matching Gaussian lower and upper prices for the operational
target. -/
def Achieved (T : Tuning M G) (ι : Type) [Fintype ι] [Nonempty ι] (s ε β : ℝ) (N : ℕ) : Prop :=
  ∃ U : Plan, U.prepaid ≤ N ∧ (∀ w, U.spent ι N w ≤ N) ∧
    ∃ decode : U.Capped ι → Model ι M s, ∀ P : Spectrum ι M, Moment P s →
      (U.capped T P N).avg (fun w => failure (During.distance G P (decode w).val ≤ ε)) ≤ β

open scoped Classical in
theorem achieved [Nonempty ι] {β : ℝ} (h : Achieves T ι s ε β N) : Achieved T ι s ε β N := by
  obtain ⟨U,hu,hv,R,hr⟩ := h
  refine ⟨U,hu,hv,R,fun P hP => le_trans (Law.mono _ ?_) (hr P hP)⟩
  intro w
  have hh : During.distance G P (R w).val ≤ metric G P (R w).val :=
    (During.operational_le G id P (R w).val).trans (eventDistance_le _ _ _)
  unfold Plan.failure
  split_ifs <;> grind

open scoped Classical in
theorem gaussian_minimax (ι : Type) [Fintype ι] [Nonempty ι]
    (hm : 0 < M) (hg : 0 < G) (hs : 0 < s) (hp : 1 / 2 < p) (hp' : p < 1) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      (∃ N : ℕ, (N:ℝ) ≤ C * Bands.price s ε ∧
        Achieved (Tuning.fixed M hg) ι s ε (1-p) N) ∧
      (∀ (i : ι) (N : ℕ), Reports i M s G ε p N → Bands.price s ε ≤ D * N) := by
  obtain ⟨C,hC,hU⟩ := gaussian_rate ι hm.le hg hs (sub_pos.mpr hp')
  obtain ⟨D,hD,hL⟩ := gaussian_lower hm hg hs hp
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [hL,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds zero_lt_one)] with ε h he he'
  obtain ⟨N,hN,hA⟩ := hU ε he he'
  exact ⟨⟨N,hN,achieved hA⟩,fun i N hf => h ι i N hf⟩


end Visible
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
