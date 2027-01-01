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

public import Papers.quantum_learning_and_measurement.LearnBridgeLabIdeal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Sharp physical Gaussian prices for the operational half trace distance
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

open Operational (clean)
open Dark (unlimitedPrice)
open Lines.Visible (darkPrice)
variable (ι : Type) [Fintype ι] [Nonempty ι] {s p : ℝ}
    (hm : 0 < M) (hg : 0 < G) (hs : 0 < s) (hp : 1 / 2 < p) (hp' : p < 1)

include hm hg hs hp hp'

theorem ideal_minimax :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      (∃ N : ℕ, (N:ℝ) ≤ C * Bands.price s ε ∧ Fitted ι M s G ε p clean 2 N ∧
        Ideal ι M s G ε p 2 N) ∧
      (∀ r N, Ideal ι M s G ε p r N → Bands.price s ε ≤ D * N) := by
  obtain ⟨C,hc,hu⟩ := Dark.two_batches ι hm.le hg hs (sub_pos.mpr hp')
  obtain ⟨_,D,_,hd,hl⟩ := Operational.ideal_minimax ι hm hg hs hp hp'
  refine ⟨C,D,hc,hd,?_⟩
  filter_upwards [hu,hl] with ε hU hL
  obtain ⟨N,hN,hA⟩ := hU clean rfl
  have hf := fitted hA
  exact ⟨⟨N,by simpa [clean] using hN,hf,hf.solves.ideal⟩,fun r n h => hL.2 r n h.enlarge⟩

theorem noisy_minimax :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ (B : BinaryDevice) (r : ℕ),
        (∃ N : ℕ, B.κ * N ≤ C * darkPrice s ε B.ρ (r+1) ∧
          Fitted ι M s G ε p B (r+1) N ∧ Solves ι M s G ε p B (r+1) N) ∧
        (∀ N, Solves ι M s G ε p B (r+1) N →
          darkPrice s ε B.ρ (r+1) ≤ D * (B.κ * N)) := by
  obtain ⟨C,hc,hu⟩ := Dark.Board.noisy_upper ι hm.le hg hs (sub_pos.mpr hp')
  obtain ⟨_,D,_,hd,hl⟩ := Operational.noisy_minimax ι hm hg hs hp hp'
  refine ⟨C,D,hc,hd,?_⟩
  filter_upwards [hu,hl] with ε hU hL
  intro B r
  obtain ⟨N,K,hN,hK,hp⟩ := hU B r
  have hf : Fitted ι M s G ε p B (r+1) N := fitted ⟨K,hK,hp⟩
  exact ⟨⟨N,hN,hf,hf.solves⟩,fun n h => (hL B r).2 n h.accurate⟩

theorem noisy_unrestricted :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∃ r : ℕ, 2 ≤ r ∧ ∀ B : BinaryDevice,
        (∃ N : ℕ, (N:ℝ) ≤ C * unlimitedPrice s ε B ∧
          Fitted ι M s G ε p B r N ∧ Solves ι M s G ε p B r N) ∧
        (∀ j N, Solves ι M s G ε p B j N →
          unlimitedPrice s ε B ≤ D * N) := by
  obtain ⟨C,hc,hu⟩ := Dark.unrestricted_upper ι hm.le hg hs (sub_pos.mpr hp')
  obtain ⟨_,D,_,hd,hl⟩ := Operational.noisy_unrestricted ι hm hg hs hp hp'
  refine ⟨C,D,hc,hd,?_⟩
  filter_upwards [hu,hl] with ε hU hL
  obtain ⟨r,hr,h⟩ := hU
  obtain ⟨_,_,hL⟩ := hL
  refine ⟨r,hr,fun B => ?_⟩
  obtain ⟨N,hN,hA⟩ := h B
  have hf := fitted hA
  exact ⟨⟨N,hN,hf,hf.solves⟩,fun j n h => (hL B).2 j n h.accurate⟩


end Lab
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
