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

public import Papers.quantum_learning_and_measurement.LearnBridgeIdealSurveyReliability
public import Papers.quantum_learning_and_measurement.LearnBridgeLabPrice

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Sharp least counts via the prescribed two-round plan on the full moment class
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
namespace Readout


open Calibration ProductTest Samples Bands Tuning

variable {G σ δ C r : ℝ} {J : ℕ} [Nonempty ι]
  (T : Tuning M G) (P : Spectrum ι M)

namespace Plan
variable (U : Plan)
variable {β ε : ℝ} {N : ℕ}
open Operational (clean)
open Fleet

open scoped Classical in
/-- `provision` is given by `costFactor T ι β * rescale s (ratio T ι s β)`. -/
def provision (ι : Type) [Fintype ι] (s β : ℝ) :=
  costFactor T ι β * rescale s (ratio T ι s β)

open scoped Classical in
/-- `capAt` is given by `⌈provision T ι s β * price s ε⌉₊`. -/
def capAt (ι : Type) [Fintype ι] (s ε β : ℝ) :=
  ⌈provision T ι s β * price s ε⌉₊

open scoped Classical in
theorem provision_pos (ι : Type) [Fintype ι] [Nonempty ι] (hm : 0 ≤ M)
    (s : ℝ) (hb : 0 < β) : 0 < provision T ι s β :=
  mul_pos (inflate_pos hb (costConstant_pos T ι hm).le)
    ((pow_pos (zero_lt_one.trans_le (ratio_one T ι hm s hb)) 2).trans_le (le_max_left _ _))

open scoped Classical in
theorem survey_rate (ι : Type) [Fintype ι] [Nonempty ι] (hm : 0 ≤ M) (hs : 0 < s)
    (hb : 0 < β) (he : 0 < ε) (he' : ε ≤ 1) :
    let N := capAt T ι s ε β
    (N:ℝ) ≤ (provision T ι s β + 1) * price s ε ∧ Dark.Achievable ι M G s β ε clean 2 N := by
  intro N
  have hn : provision T ι s β * price s ε ≤ N := Nat.le_ceil _
  have ha := ratio_one T ι hm s hb
  have ha' := zero_lt_one.trans_le ha
  let δ := ε / ratio T ι s β
  obtain ⟨J,hJ⟩ := design_exists (order_pos hs) (order_le _) (div_pos he ha')
    ((div_le_one ha').mpr (he'.trans ha))
  constructor
  · rw [add_mul,one_mul]
    exact (Nat.ceil_lt_add_one (mul_nonneg (provision_pos T ι hm s hb).le
      (price_pos s he).le)).le.trans (add_le_add le_rfl (price_one s he he'))
  have hn' : costFactor T ι β * price s δ ≤ N :=
    (mul_le_mul_of_nonneg_left (price_scale s he ha')
      (inflate_pos hb (costConstant_pos T ι hm).le).le).trans
      (by rw [← mul_assoc]; exact hn)
  exact mesh_success T hm hs hb hJ hn' (mul_div_cancel₀ _ ha'.ne').le

open scoped Classical in
theorem minimax (ι : Type) [Fintype ι] [Nonempty ι] {p : ℝ}
    (hm : 0 < M) (hg : 0 < G) (hs : 0 < s) (hp : 1 / 2 < p) (hp' : p < 1) :
    let T := Tuning.fixed M hg
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      let k := capAt T ι s ε (1-p)
      ∃ N : ℕ, IsLeast (Lab.idealCosts ι M s G ε p) N ∧
        price s ε ≤ D * N ∧ N ≤ k ∧ (k:ℝ) ≤ C * price s ε ∧
        Lab.Fitted ι M s G ε p clean 2 k := by
  let T := Tuning.fixed M hg
  obtain ⟨_,D,_,hd,hl⟩ := Lab.ideal_minimax ι hm hg hs hp hp'
  have hb := sub_pos.mpr hp'
  refine ⟨provision T ι s (1-p)+1,D,
    add_pos (provision_pos T ι hm.le s hb) zero_lt_one,hd,?_⟩
  filter_upwards [hl,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds zero_lt_one)]
    with ε hε he he'
  obtain ⟨hk,ha⟩ := survey_rate T ι hm.le hs hb he he'
  have hf := Lab.fitted ha
  obtain ⟨N,hN,hNk⟩ := Lab.least (S := Lab.idealCosts ι M s G ε p)
    (N := capAt T ι s ε (1-p)) ⟨2,hf.solves.ideal⟩
  obtain ⟨j,hj⟩ := hN.1
  exact ⟨N,hN,hε.2 j N hj,hNk,hk,hf⟩


end Plan
end Readout
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
