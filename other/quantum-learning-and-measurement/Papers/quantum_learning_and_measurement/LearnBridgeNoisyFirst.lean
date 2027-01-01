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

public import Papers.quantum_learning_and_measurement.LearnBridgeNoisyFixed

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Sharp tolerance for false counts at the first moment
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
open Lines.Visible (fixedBonus overhead fullPrice freePrice)
variable {ρ A C L : ℝ}

open scoped Classical in
theorem first_price (B : BinaryDevice) (he : 0 < ε) :
    B.κ * unlimitedPrice 1 ε B = (2+B.ρ/ε)/ε^2 := by
  rw [Dark.explicit_price _ he,fullPrice,extent,inv_one,Real.rpow_neg he.le,Real.rpow_one]
  field_simp
  ring

open scoped Classical in
theorem tolerance (ι : Type) [Fintype ι] [Nonempty ι]
    (hm : 0 < M) (hg : 0 < G) (hp : 1 / 2 < p) (hp' : p < 1) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∃ r : ℕ, ∀ (B : BinaryDevice) (A : ℝ),
        (B.ρ ≤ A * ε → ∃ N : ℕ, B.κ * N ≤ C * (2+A) / ε^2 ∧
          Accurate (noisy ι M 1 G B) G ε p r N) ∧
        (∀ j N, Accurate (noisy ι M 1 G B) G ε p j N → B.κ * N ≤ A / ε^2 →
          B.ρ ≤ D * A * ε) := by
  obtain ⟨C,D,hC,hD,h⟩ := noisy_unrestricted ι hm hg zero_lt_one hp hp'
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with ε he hs
  have ht : 0 < ε := hs
  obtain ⟨r,_,hr⟩ := he
  refine ⟨r,fun B A => ?_⟩
  obtain ⟨⟨N,hN,hp⟩,hl⟩ := hr B
  constructor
  · intro ha
    refine ⟨N,(mul_le_mul_of_nonneg_left hN B.contrast.le).trans ?_,hp⟩
    rw [mul_left_comm,first_price B ht,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (add_le_add le_rfl ((div_le_iff₀ ht).mpr ha)) (sq_nonneg _)) hC.le
  intro j n h hn
  have hu := mul_le_mul_of_nonneg_left (hl j n h) B.contrast.le
  rw [first_price B ht,mul_left_comm B.κ] at hu
  have hh := hu.trans (mul_le_mul_of_nonneg_left hn hD.le)
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right (sq_pos_of_pos ht)] at hh
  exact (div_le_iff₀ ht).mp (le_trans (le_add_of_nonneg_left zero_le_two) hh)

open scoped Classical in
theorem two_necessary (ι : Type) [Fintype ι] [Nonempty ι]
    (hm : 0 < M) (hg : 0 < G) (hp : 1 / 2 < p) (hp' : p < 1) (A : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (B : BinaryDevice) (N : ℕ),
      Accurate (noisy ι M 1 G B) G ε p 1 N → A / ε^2 ≤ B.κ * N := by
  obtain ⟨_,D,_,hD,h⟩ := noisy_minimax ι hm hg zero_lt_one hp hp'
  filter_upwards [h,self_mem_nhdsWithin,
    (extent_tends zero_lt_one).eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp (extent_tends zero_lt_one)).eventually
      (eventually_ge_atTop (D*A))] with ε he hs hL hlog
  intro B N hn
  apply le_of_mul_le_mul_left _ hD
  refine le_trans ?_ ((he B 0).2 N hn)
  have ht : 0 < ε := hs
  have hl : 1 ≤ extent 1 ε := hL
  have ho := Visible.overhead_nonneg B.rho_nonneg ht.le hl 1
  rw [Visible.darkPrice,Visible.fixedBonus,ite_eq_left ⟨rfl,rfl⟩,← mul_div_assoc]
  exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_right
    (le_trans hlog (le_add_of_nonneg_left zero_le_one)) (sq_nonneg _))
    (mul_nonneg (div_nonneg (zero_le_one.trans hl) ht.le) (add_nonneg zero_le_one ho))


end Operational
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
