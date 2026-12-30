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

public import Papers.quantum_learning_and_measurement.LearnBridgePlanStoppedFit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform rescaling through the actual integer preparation limit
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

namespace Book
variable (R : Book ι M G)

open Lines.Visible (darkPrice)

variable {β ε : ℝ}

open scoped Classical in
theorem high_power (s : ℝ) : ∃ j : ℕ, Project.Strong s (2*j) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (max (8/Bands.order s) (1+4*s))
  refine ⟨j,hj.trans_le ?_⟩
  exact_mod_cast (show j ≤ 2*j by omega)

open scoped Classical in
theorem limit_price (j : ℕ) (hb : 0 < β) (hd : Cover R.s R.δ R.J)
    (ha : 1 ≤ A) (he : ε = A * R.δ) (he' : ε ≤ 1) :
    R.B.κ * R.limit β j ≤ (chargeFactor R.T ι R.s β j * markup R.s A + 1) *
      darkPrice R.s ε R.B.ρ (R.N+1) := by
  have hs := hd.positive
  have hδ := hd.accuracy
  have hε : 0 < ε := he ▸ mul_pos (zero_lt_one.trans_le ha) hδ
  have hκ := R.B.contrast
  have hi := chargeFactor_pos R.T ι R.s hb j
  have hq := mul_pos hi (gross_pos R.B R.s hδ R.J R.N)
  have hh := mul_le_mul_of_nonneg_left
    (Nat.ceil_lt_add_one (div_nonneg hq.le hκ.le)).le hκ.le
  rw [mul_add,mul_div_cancel₀ _ hκ.ne',mul_one] at hh
  rw [add_mul,mul_assoc,one_mul]
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left
    (adjusted _ _ hd ha he he') hi.le) (R.B.valid.trans (price_one _ _ hs hε he')))

open scoped Classical in
/-- `design` is given by `⟨B,T,s,δ,N,J⟩`. -/
def design (ι : Type) (T : Tuning M G) (s δ : ℝ) (J : ℕ) (B : BinaryDevice) (N : ℕ) :
    Book ι M G := ⟨B,T,s,δ,N,J⟩

open scoped Classical in
theorem uniform (ι : Type) [Fintype ι] [Nonempty ι] (T : Tuning M G)
    (hm : 0 ≤ M) (hs : 0 < s) (hb : 0 < β) :
    ∃ (C : ℝ) (j : ℕ), 0 < C ∧ Project.Strong s (2*j) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ J,
        let δ := ε / ratio T ι s β j
        Cover s δ J ∧ ∀ (B : BinaryDevice) (N : ℕ),
          B.κ * (design ι T s δ J B N).limit β j ≤ C * darkPrice s ε B.ρ (N+1) ∧
          Achievable ι M G s β ε B (N+1) ((design ι T s δ J B N).limit β j) := by
  obtain ⟨j,hj⟩ := high_power s
  have hj' := (hj.exponent hs).1
  let a := ratio T ι s β j
  have ha : 1 ≤ a := factor_ge ι hm hs G (multiple_pos T ι s hb j).le (by omega : 1 ≤ j)
  have ha' := zero_lt_one.trans_le ha
  refine ⟨chargeFactor T ι s β j * markup s a + 1,j,
    add_pos (mul_pos (chargeFactor_pos T ι s hb j) (markup_pos hs ha)) zero_lt_one,hj,?_⟩
  filter_upwards [Board.rescale_layout hs ha',
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds zero_lt_one)]
    with ε hε he'
  obtain ⟨_,J,hd⟩ := hε
  refine ⟨J,hd.frame,fun B N => ?_⟩
  let Z := design ι T s (ε/a) J B N
  have he : ε = a*Z.δ := (mul_div_cancel₀ ε ha'.ne').symm
  exact ⟨Z.limit_price j hb hd.frame ha he he',Z.achievable hm hd.frame hj hb he.ge⟩


end Book

end Plan
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
