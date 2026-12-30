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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkGuarantee

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform choice of allocation and integer budget at the claimed noisy rate
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples

variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0 : ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

variable {R u A : ℝ}

open Wick.Readout
variable {G D : ℝ} {T : Tuning M G} {P Q : Spectrum ι M}

open Bands Spectrum
variable {J ℓ l : ℕ} {S : Finset ℤ} {σ α β C : ℝ}

variable {K N p₀ : ℕ} {η : ℝ}

variable {F : ℤ → Feature ι}

variable {H : ℤ → Feature ι}

variable {a₀ m₀ i₀ : ℕ}

namespace Board
open Issue

variable (d₀ : Board ι M G s)
variable [Nonempty ι]

open Lines.Visible (darkPrice)

open scoped Classical in
theorem limit_price (hb : 0 < β) (ha : 1 ≤ a) (he : ε = a * d₀.δ) (he' : ε ≤ 1) :
    d₀.device.κ * d₀.limit β ≤
    (inflate β (expense d₀.tune ι s) * markup s a + 1) *
      darkPrice s ε d₀.device.ρ (d₀.r+1) := by
  have hs := d₀.power.positive
  have hδ := d₀.layout.frame.accuracy
  have hε : 0 < ε := he ▸ mul_pos (zero_lt_one.trans_le ha) hδ
  have hκ := d₀.device.contrast
  have hi := inflate_pos hb (expense_pos d₀.tune ι d₀.mass hs)
  have hq : 0 < d₀.provision β := mul_pos hi (gross_pos _ _ hδ _ _)
  have hh := mul_le_mul_of_nonneg_left
    (Nat.ceil_lt_add_one (div_nonneg hq.le hκ.le)).le hκ.le
  rw [mul_add,mul_div_cancel₀ _ hκ.ne',mul_one] at hh
  rw [add_mul,mul_assoc,one_mul]
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left
    (adjusted _ _ d₀.layout.frame ha he he') hi.le)
    (d₀.device.valid.trans (price_one _ _ hs hε he')))

open scoped Classical in
theorem rescale_layout (hs : 0 < s) (ha : 0 < a) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ K J, Layout s (ε/a) K J := by
  have hh : Tendsto (fun ε : ℝ => ε/a) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [zero_div,id_eq] using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi (0:ℝ)) ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).div_const a))
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact div_pos hε ha
  exact hh.eventually (eventually_layout hs)

open scoped Classical in
theorem uniform (ι : Type) [Fintype ι] [Nonempty ι] (T : Tuning M G)
    (hm : 0 ≤ M) (hs : 0 < s) (hb : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (B : BinaryDevice) (r : ℕ),
      ∃ d : Board ι M G s, d.device = B ∧ d.tune = T ∧ d.r = r ∧
        B.κ * d.limit β ≤ C * darkPrice s ε B.ρ (r+1) ∧
        ∀ P : Spectrum ι M, Moment P s → (d.prob P).avg (fun w =>
          mark (ε < Wick.During.distance G P (d.answer β (d.limit β) w).val)) ≤ β := by
  obtain ⟨j,hj⟩ := exponent_exists hs
  let A := inflate β (firstRisk T ι)
  have hA : 0 < A := inflate_pos hb (firstRisk_pos T ι hm)
  let a := ratio T ι s β A j
  have hC := inflate_pos hb (risk_pos T ι hm hA.le hj)
  have ha : 1 ≤ a := amplification_ge ι G hm hA.le hC.le hj
  have ha' := zero_lt_one.trans_le ha
  refine ⟨inflate β (expense T ι s) * markup s a + 1,
    add_pos (mul_pos (inflate_pos hb (expense_pos T ι hm hs)) (markup_pos hs ha)) zero_lt_one,?_⟩
  filter_upwards [rescale_layout hs ha',
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds zero_lt_one)]
    with ε hε he'
  obtain ⟨K,J,hd⟩ := hε
  intro B r
  obtain ⟨m,hl⟩ := ladder_exists (search_size J) r
  let d : Board ι M G s := ⟨B,T,ε/a,A,K,J,r,m,j,hm,hA.le,hd,hl,hj⟩
  have he : ε = a*d.δ := (mul_div_cancel₀ ε ha'.ne').symm
  exact ⟨d,rfl,rfl,rfl,d.limit_price hb ha he he',fun _ hp =>
    d.guarantee hp hb le_rfl (taps_ge _ _) he.ge⟩


end Board
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
