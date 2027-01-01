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

public import Papers.quantum_learning_and_measurement.LearnBridgeLabLimit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Minimax preparation counts, uniformly over all detectors and batch limits
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Stationary
namespace Lab
open Control (Joint)
open Control.Joint (atom atom_norm)
open Control.Readout (Detector)
open Control.Feedback (Instrument)
open Control.Setting (send)
open Control.Cq (State Test Post release)
open Wick (Receiver)
open Wick.Readout (Budget Tuning Setup Levels)
open Wick.During (Program Recorded)
open Boson (Space vacuum transit Exposure Collected prepared)
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]
    {X : Type} {ι : Type} [Fintype ι] {M G l b r : ℝ}
    {A : Budget ι G} {D : X → Spectrum ι M}
    {v : ∀ x, Joint (Space (D x).Space) H} {Q : X → State Ω I}
    {μ : X → Measure Ω} {ν : Measure Y} {n d : ℕ}



open scoped Classical in
theorem least {S : Set ℕ} {N : ℕ} (h : N ∈ S) : ∃ k, IsLeast S k ∧ k ≤ N := by
  have hs : ∃ k, k ∈ S := ⟨N,h⟩
  exact ⟨Nat.find hs,⟨Nat.find_spec hs,fun _ he => Nat.find_min' hs he⟩,Nat.find_min' hs h⟩

open Operational (clean)
open Dark (unlimitedPrice)
open Lines.Visible (darkPrice)
variable (ι : Type) [Fintype ι] [Nonempty ι] {s p : ℝ}
    (hm : 0 < M) (hg : 0 < G) (hs : 0 < s) (hp : 1 / 2 < p) (hp' : p < 1)

include hm hg hs hp hp'

open scoped Classical in
theorem gaussian :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∃ N : ℕ, IsLeast (idealCosts ι M s G ε p) N ∧
        Bands.price s ε ≤ D * N ∧
        ∃ k : ℕ, N ≤ k ∧ (k:ℝ) ≤ C * Bands.price s ε ∧ Fitted ι M s G ε p clean 2 k := by
  obtain ⟨C,D,hc,hd,h⟩ := ideal_minimax ι hm hg hs hp hp'
  refine ⟨C,D,hc,hd,?_⟩
  filter_upwards [h] with ε hε
  obtain ⟨⟨k,hk,hf,hi⟩,hn⟩ := hε
  obtain ⟨N,hN,hNk⟩ := least (S := idealCosts ι M s G ε p) (N := k) ⟨2,hi⟩
  obtain ⟨j,hj⟩ := hN.1
  exact ⟨N,hN,hn j N hj,k,hNk,hk,hf⟩

open scoped Classical in
theorem dark :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ L : Limit, ∃ j, L.allows j ∧ ∀ B : BinaryDevice,
        ∃ N : ℕ, IsLeast (costs ι M s G ε p B L) N ∧
          L.price s ε B.ρ ≤ D * (B.κ * N) ∧
          ∃ k : ℕ, N ≤ k ∧ B.κ * k ≤ C * L.price s ε B.ρ ∧ Fitted ι M s G ε p B j k := by
  obtain ⟨C,D,hc,hd,h⟩ := noisy_minimax ι hm hg hs hp hp'
  refine ⟨C,D,hc,hd,?_⟩
  filter_upwards [h,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds zero_lt_one)]
    with ε hε he he'
  intro L
  obtain ⟨j,hj,h⟩ := L.attained hs he he'
  refine ⟨j+1,hj,fun B => ?_⟩
  obtain ⟨k,hk,hf,hi⟩ := (hε B j).1
  obtain ⟨N,hN,hNk⟩ := least (S := costs ι M s G ε p B L) (N := k) ⟨j+1,hj,hi⟩
  obtain ⟨r,hr,hp⟩ := necessary hs he he' hN.1
  rw [h] at hk
  exact ⟨N,hN,hp.trans ((hε B r).2 N hr),k,hNk,hk,hf⟩


end Lab
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
