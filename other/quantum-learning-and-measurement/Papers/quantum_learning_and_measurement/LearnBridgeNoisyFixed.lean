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

public import Papers.quantum_learning_and_measurement.LearnBridgeNoisyAsymptotics

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Fixed positive errors cost an unbounded premium at every fixed finite batch count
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
theorem premium_event (hs : 0 < s) (hr : 0 < ρ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧
      fullPrice s ε ρ ≤ 3 * (ρ * (extent s ε / ε^2)) ∧
      ∀ r, premium s ε ρ r ≤ darkPrice s ε ρ r ∧
        darkPrice s ε ρ r ≤ 5 * premium s ε ρ r := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hr),
    (extent_tends hs).eventually (eventually_ge_atTop 1),
    (extent_tends hs).eventually (eventually_ge_atTop (1/ρ))] with ε he ha hL hu
  have he' : 0 < ε := he
  have hb : 1 ≤ ρ * extent s ε := by rw [mul_comm]; exact (div_le_iff₀ hr).mp hu
  refine ⟨he,?_,premium_bounds he hL ha hb⟩
  have h₁ := div_le_div_of_nonneg_right hb (sq_nonneg ε)
  have h₂ := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha (zero_le_one.trans hL)) (sq_nonneg ε)
  rw [mul_div_assoc] at h₁ h₂
  have h₃ : ε * extent s ε / ε^2 = extent s ε / ε := by field_simp
  rw [mul_div_assoc] at h₃
  rw [h₃,mul_div_assoc] at h₂
  unfold fullPrice
  linarith

open scoped Classical in
theorem fixed_detector (ι : Type) [Fintype ι] [Nonempty ι]
    (hm : 0 < M) (hg : 0 < G) (hs : 0 < s) (hp : 1 / 2 < p) (hp' : p < 1)
    (hb : 0 < B.b) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ r : ℕ, (∃ N : ℕ, B.κ * N ≤ C * premium s ε B.ρ (r+1) ∧
        Accurate (noisy ι M s G B) G ε p (r+1) N) ∧
      (∀ N, Accurate (noisy ι M s G B) G ε p (r+1) N →
        premium s ε B.ρ (r+1) ≤ D * (B.κ * N)) := by
  obtain ⟨C,D,hC,hD,he⟩ := noisy_minimax ι hm hg hs hp hp'
  refine ⟨C*5,D,by positivity,hD,?_⟩
  filter_upwards [he,premium_event hs (B.rho_pos hb)] with ε ht hk
  intro r
  obtain ⟨⟨N,hN,hp⟩,hl⟩ := ht B r
  rw [mul_assoc C]
  exact ⟨⟨N,hN.trans (mul_le_mul_of_nonneg_left (hk.2.2 _).2 hC.le),hp⟩,
    fun n h => (hk.2.2 _).1.trans (hl n h)⟩

open scoped Classical in
theorem any_fixed_depth (ι : Type) [Fintype ι] [Nonempty ι]
    (hm : 0 < M) (hg : 0 < G) (hs : 0 < s) (hp : 1 / 2 < p) (hp' : p < 1)
    (hb : 0 < B.b) (r : ℕ) (hA : 0 < A) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ N,
      Accurate (noisy ι M s G B) G ε p r N → A * unlimitedPrice s ε B ≤ N := by
  obtain ⟨_,D,_,hD,he⟩ := fixed_detector ι hm hg hs hp hp' hb
  filter_upwards [he,premium_event hs (B.rho_pos hb),
    (depth_tends hs (r+1)).eventually (eventually_ge_atTop (D*A*3)),
    (extent_tends hs).eventually (eventually_ge_atTop 0)] with ε ht hk hd hl
  intro N h
  have hh := (ht r).2 N (h.relax (Nat.le_succ _) le_rfl)
  apply le_of_mul_le_mul_left _ B.contrast
  rw [mul_left_comm,Dark.explicit_price s hk.1]
  apply le_of_mul_le_mul_left _ hD
  refine le_trans ?_ hh
  have hr := B.rho_nonneg
  have hl' : 0 ≤ extent s ε := hl
  have hu := mul_le_mul_of_nonneg_left hk.2.1 (mul_pos hD hA).le
  rw [mul_assoc D A,← mul_assoc (D*A) 3] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right hd (by positivity))


end Operational
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
