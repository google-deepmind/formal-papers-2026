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

public import Papers.quantum_learning_and_measurement.ReceiverCoupledSum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Charging only the panels outside each of the five blocks
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


variable {δ a c k : ℝ} {w : Fit} {r : Row}
variable {ps : List Sample} {gs : List (List Sample)}
variable {rs : List Row} {K : Row → ℝ}

variable {ε b : ℝ}

theorem missing (hg : gs.flatten.length = 200) (he : permitted ε gs.flatten)
    (hp : ps ∈ gs) :
    ratio gs.flatten ≤ ratio ps * limit^(200-ps.length) := by
  obtain ⟨xs,hx,hl,hr⟩ := outside he hp
  rw [hr,mul_comm]
  have ha : xs.length = 200-ps.length := by omega
  rw [← ha]
  exact mul_le_mul_of_nonneg_left (ratio_ceiling hx) (ratio_pos (permissible_block he hp)).le

theorem weight_noise (ha : 0 ≤ b) (h : permitted ε ps)
    (hp : Envelope w r (old ps)) (hu : b ≤ ratio ps * limit ^ (200 - ps.length)) :
    coeff w ps ^ 2 * b^2 ≤ price r * reference^2 := by
  have hn := ratio_pos h
  have h0 := mul_nonneg (base_pos ps.length).le (speed_nonneg w (old ps))
  have hc : 0 ≤ coeff w ps := div_nonneg h0 hn.le
  have ht : coeff w ps * b ≤ original w ps * limit^(200-ps.length) := by
    refine (mul_le_mul_of_nonneg_left hu hc).trans_eq ?_
    rw [← mul_assoc,coeff,div_mul_cancel₀ _ hn.ne']
  rw [← mul_pow,price,← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg hc ha)
  apply le_trans ht
  rw [original,size_eq hp]
  have hl := zero_le_one.trans limit_ge
  have hh := mul_le_mul_of_nonneg_left hp.large (base_pos r.n).le
  exact (mul_le_mul_of_nonneg_right hh (pow_nonneg hl _)).trans_eq (by ring)

theorem weighted_noise (ha : 0 ≤ b) (he : permitted ε gs.flatten)
    (hp : List.Forall₂ (Envelope w) rs (grouped gs))
    (hb : ∀ ps ∈ gs, b ≤ ratio ps * limit ^ (200 - ps.length)) :
    noise w gs * b^2 ≤ prices rs * reference^2 := by
  induction gs generalizing rs with
  | nil =>
    cases hp
    simp [noise,prices]
  | cons ps gs ih =>
    cases hp with
    | @cons r _ rs _ h hs =>
      have hv := weight_noise ha (permissible_block he List.mem_cons_self) h
        (hb ps List.mem_cons_self)
      have ht := ih (fun p hm => he p (List.mem_append_right _ hm)) hs
        (fun u hu => hb u (List.mem_cons_of_mem ps hu))
      have hn : noise w (ps::gs) = coeff w ps ^ 2 + noise w gs := rfl
      have hr : prices (r::rs) = price r + prices rs := rfl
      rw [hn,hr,add_mul,add_mul]
      exact add_le_add hv ht

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
