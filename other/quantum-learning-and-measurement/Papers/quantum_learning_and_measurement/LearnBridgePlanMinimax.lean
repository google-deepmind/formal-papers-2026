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

public import Papers.quantum_learning_and_measurement.LearnBridgePlanPrice
public import Papers.quantum_learning_and_measurement.LearnBridgeLabPrice

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The prescribed projected fit attains the least-count rate uniformly over all detectors
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Plan
open Calibration ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {N L : ℕ}
open Fleet

open Lab
open Book (design ratio)
open Wick.Readout (Tuning)

open scoped Classical in
theorem minimax (ι : Type) [Fintype ι] [Nonempty ι] {q : ℝ}
    (hm : 0 < M) (hg : 0 < G) (hs : 0 < s) (hq : 1 / 2 < q) (hq' : q < 1) :
    let T := Tuning.fixed M hg
    ∃ (C D : ℝ) (j : ℕ), 0 < C ∧ 0 < D ∧ Project.Strong s (2*j) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ J,
        let δ := ε / ratio T ι s (1-q) j
        Cover s δ J ∧ ∀ L : Limit, ∃ r, L.allows (r+1) ∧ ∀ B : BinaryDevice,
          let R := design ι T s δ J B r
          let k := R.limit (1-q) j
          ∃ N : ℕ, IsLeast (costs ι M s G ε q B L) N ∧
            L.price s ε B.ρ ≤ D * (B.κ * N) ∧
            N ≤ k ∧ B.κ * k ≤ C * L.price s ε B.ρ ∧ Fitted ι M s G ε q B (r+1) k := by
  let T := Tuning.fixed M hg
  obtain ⟨C,j,hc,hj,h⟩ := Book.uniform ι T hm.le hs (sub_pos.mpr hq')
  obtain ⟨_,D,_,hd,hl⟩ := noisy_minimax ι hm hg hs hq hq'
  refine ⟨C,D,j,hc,hd,hj,?_⟩
  filter_upwards [h,hl,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds zero_lt_one)]
    with ε hε h₁ he he'
  obtain ⟨J,hd',ha⟩ := hε
  refine ⟨J,hd',fun L => ?_⟩
  obtain ⟨r,hr,hh⟩ := L.attained hs he he'
  refine ⟨r,hr,fun B => ?_⟩
  obtain ⟨hk,hk'⟩ := ha B r
  have hf := Lab.fitted hk'
  let R := design ι T s (ε / ratio T ι s (1-q) j) J B r
  obtain ⟨N,hN,hNk⟩ := Lab.least (S := costs ι M s G ε q B L) (N := R.limit (1-q) j)
    ⟨r+1,hr,hf.solves⟩
  obtain ⟨u,hu,hp⟩ := necessary hs he he' hN.1
  rw [hh] at hk
  exact ⟨N,hN,hp.trans ((h₁ B u).2 N hu),hNk,hk,hf⟩


end Plan
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
