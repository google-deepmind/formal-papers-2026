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
public import Papers.quantum_learning_and_measurement.LearnBridgeLabPrice

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The price of a batch limit in preparations

Compare two attained minima for the same field, detector and accuracy.
The constants and the accuracy threshold for the comparison hold at all
positive finite batch counts at once.
-/

open Filter Topology
noncomputable section
namespace QuantumLearning.Stationary.Lab
open Info Bands Lines.Visible

variable (ι : Type) [Fintype ι] [Nonempty ι] {M s G p : ℝ}
    (hm : 0 < M) (hg : 0 < G) (hs : 0 < s) (hp : 1 / 2 < p) (hp' : p < 1)
    {B : BinaryDevice} (hb : 0 < B.b)

include hm hg hs hp hp' hb

theorem batch_ratio :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∃ U : ℕ, IsLeast (costs ι M s G ε p B .unlimited) U ∧ 0 < (U:ℝ) ∧
        ∀ r : ℕ, ∃ N : ℕ, IsLeast (costs ι M s G ε p B (.finite r)) N ∧
          depth (r+1) (extent s ε) ≤ A * (N / (U:ℝ)) ∧
          N / (U:ℝ) ≤ D * depth (r+1) (extent s ε) := by
  obtain ⟨C,K,hC,hK,he⟩ := dark ι hm hg hs hp hp'
  refine ⟨C*6*K,C*5*K,by positivity,by positivity,?_⟩
  filter_upwards [he,Operational.premium_event hs (B.rho_pos hb),
    (Operational.extent_tends hs).eventually (eventually_ge_atTop 1)]
    with ε hε hE hx
  have hL : 0 < extent s ε := zero_lt_one.trans_le hx
  have he' := hE.1
  have hκ := B.contrast
  have hρ := B.rho_pos hb
  let q := B.ρ * (extent s ε / ε^2)
  have hq : 0 < q := by unfold q; positivity
  have bounds (L : Limit) : ∃ N : ℕ, IsLeast (costs ι M s G ε p B L) N ∧
      L.price s ε B.ρ ≤ K * (B.κ * N) ∧ B.κ * N ≤ C * L.price s ε B.ρ := by
    obtain ⟨_,_,h⟩ := hε L
    obtain ⟨N,hN,hk,k,hNk,hu,_⟩ := h B
    exact ⟨N,hN,hk,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hNk) hκ.le).trans hu⟩
  obtain ⟨U,hU,hu,hu'⟩ := bounds .unlimited
  have hfree := full_free s B.rho_nonneg he'
  have h₁ : q ≤ K * (B.κ * U) := by
    have hv : 0 ≤ 1/ε^2 + extent s ε/ε := by positivity
    exact (le_add_of_nonneg_left hv).trans (hfree.1.trans hu)
  have h₂ : B.κ * U ≤ C * (6*q) := by
    apply hu'.trans
    refine mul_le_mul_of_nonneg_left (hfree.2.trans ?_) hC.le
    change 2*fullPrice s ε B.ρ ≤ 6*(B.ρ * (extent s ε / ε^2))
    linarith only [hE.2.1]
  have hpos : 0 < (U:ℝ) := by
    have hh := hq.trans_le h₁
    exact pos_of_mul_pos_right (pos_of_mul_pos_right hh hK.le) hκ.le
  refine ⟨U,hU,hpos,?_⟩
  intro r
  obtain ⟨N,hN,hn,hn'⟩ := bounds (.finite r)
  let d := depth (r+1) (extent s ε)
  have hd : 0 ≤ d := zero_le_one.trans (depth_one _ hx)
  have h₃ : d*q ≤ K*(B.κ*N) := (hE.2.2 (r+1)).1.trans hn
  have h₄ : B.κ*N ≤ C*(5*(d*q)) :=
    hn'.trans (mul_le_mul_of_nonneg_left (hE.2.2 (r+1)).2 hC.le)
  refine ⟨N,hN,?_,?_⟩
  · rw [← mul_div_assoc,le_div_iff₀ hpos]
    apply le_of_mul_le_mul_left _ hκ
    calc
      _ = d*(B.κ*U) := by dsimp [d]; ring
      _ ≤ d*(C*(6*q)) := mul_le_mul_of_nonneg_left h₂ hd
      _ = C*6*(d*q) := by ring
      _ ≤ C*6*(K*(B.κ*N)) := mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ = _ := by ring
  · rw [div_le_iff₀ hpos]
    apply le_of_mul_le_mul_left _ hκ
    calc
      _ ≤ C*(5*(d*q)) := h₄
      _ ≤ C*(5*(d*(K*(B.κ*U)))) := by gcongr
      _ = _ := by dsimp [d]; ring

theorem batch_divergence (r : ℕ) (a : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ U : ℕ, IsLeast (costs ι M s G ε p B .unlimited) U ∧
      ∀ n ∈ costs ι M s G ε p B (.finite r), a*U < n := by
  obtain ⟨A,_,hA,_,he⟩ := batch_ratio ι hm hg hs hp hp' hb
  filter_upwards [he,(Operational.depth_tends hs (r+1)).eventually
    (eventually_gt_atTop (A*a))] with ε hε h
  obtain ⟨U,hU,hu,hN⟩ := hε
  obtain ⟨N,hN,hk,_⟩ := hN r
  exact ⟨U,hU,fun n hn =>
    ((lt_div_iff₀ hu).mp (lt_of_mul_lt_mul_left (h.trans_le hk) hA.le)).trans_le
      (Nat.cast_le.mpr (hN.2 hn))⟩

end QuantumLearning.Stationary.Lab
end

end Papers.quantum_learning_and_measurement
