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

public import Papers.quantum_learning_and_measurement.LearnBridgeNoisyCriterion

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Minimax price with arbitrary within-exposure records and one noisy bit
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}
namespace Operational
open Info ProductTest Calibration Bands Spectrum Wick

variable {X Y J O I U : Type} [Fintype J] [Fintype U]
    {D : X → Spectrum ι M} {G ε p β : ℝ} {B : BinaryDevice}
    {r N k : ℕ} {i : ι} {P : Spectrum ι M}
open Lines
open Lines.Visible (Restricted Hit)
open Dark (Hardware Achievable mark)
open Lines.Visible (darkPrice)
open Dark (unlimitedPrice)

open scoped Classical in
theorem noisy_minimax (ι : Type) [Fintype ι] [Nonempty ι]
    (hm : 0 < M) (hg : 0 < G) (hs : 0 < s) (hp : 1 / 2 < p) (hp' : p < 1) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ (B : BinaryDevice) (r : ℕ),
        (∃ N : ℕ, B.κ * N ≤ C * darkPrice s ε B.ρ (r+1) ∧
          Accurate (noisy ι M s G B) G ε p (r+1) N) ∧
        (∀ N, Accurate (noisy ι M s G B) G ε p (r+1) N →
          darkPrice s ε B.ρ (r+1) ≤ D * (B.κ * N)) := by
  obtain ⟨C,hc,hu⟩ := Dark.Board.noisy_upper ι hm.le hg hs (sub_pos.mpr hp')
  obtain ⟨D,hd,hl⟩ := Visible.dark_lower hm hg hs hp
  refine ⟨C,D,hc,hd,?_⟩
  filter_upwards [hu,hl] with ε hU hL
  intro B r
  obtain ⟨N,K,hN,hK,hp⟩ := hU B r
  exact ⟨⟨N,hN,from_hardware ⟨K,hK,hp⟩⟩,fun n h =>
    hL B r n ι _ (h.restrict (Classical.arbitrary ι))⟩

open scoped Classical in
theorem noisy_unrestricted (ι : Type) [Fintype ι] [Nonempty ι]
    (hm : 0 < M) (hg : 0 < G) (hs : 0 < s) (hp : 1 / 2 < p) (hp' : p < 1) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∃ r : ℕ, 2 ≤ r ∧ ∀ B : BinaryDevice,
        (∃ N : ℕ, (N:ℝ) ≤ C * unlimitedPrice s ε B ∧
          Accurate (noisy ι M s G B) G ε p r N) ∧
        (∀ j N, Accurate (noisy ι M s G B) G ε p j N →
          unlimitedPrice s ε B ≤ D * N) := by
  obtain ⟨C,hc,hu⟩ := Dark.unrestricted_upper ι hm.le hg hs (sub_pos.mpr hp')
  obtain ⟨D,hd,hl⟩ := Visible.dark_lower hm hg hs hp
  refine ⟨C,D,hc,hd,?_⟩
  filter_upwards [hu,hl,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds zero_lt_one)]
    with ε hU hL he he'
  obtain ⟨r,hr,h⟩ := hU
  refine ⟨r,hr,fun B => ?_⟩
  obtain ⟨N,hN,hP⟩ := h B
  refine ⟨⟨N,hN,from_hardware hP⟩,fun j n h => ?_⟩
  have hb := hL B j n ι _ ((h.relax (Nat.le_succ j) le_rfl).restrict (Classical.arbitrary ι))
  apply le_of_mul_le_mul_left _ B.contrast
  rw [Dark.explicit_price s he,mul_left_comm B.κ D]
  exact ((Visible.full_free s B.rho_nonneg he).1.trans
    (Visible.free_finite hs B.rho_nonneg he he' _)).trans hb


end Operational
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
