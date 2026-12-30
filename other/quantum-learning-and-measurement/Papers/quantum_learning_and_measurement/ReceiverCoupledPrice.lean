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

public import Papers.quantum_learning_and_measurement.ReceiverCoupledPanel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The price of a change of the single-readout slope in one block
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


/-- `weight` is given by `visibility ps.length ^ 2 * blockSpeed w (old ps) / reference`. -/
def weight (w : Fit) (ps : List Sample) := visibility ps.length ^ 2 * blockSpeed w (old ps) /
    reference

/-- `bill` is given by `c*r.upper + r.n/200*k*δ`. -/
def bill (δ c k : ℝ) (r : Row) := c*r.upper + r.n/200*k*δ

variable {δ a c k : ℝ} {w : Fit} {r : Row}
variable {ps : List Sample} {gs : List (List Sample)}

theorem size_eq (h : Envelope w r (old ps)) : ps.length = r.n :=
  (old_length _).symm.trans h.len

theorem weight_bounds (h : Envelope w r (old ps)) :
    0 ≤ weight w ps ∧ r.left ≤ weight w ps ∧ weight w ps ≤ r.right := by
  have hs := sq_nonneg (visibility r.n)
  unfold weight
  rw [size_eq h]
  refine ⟨div_nonneg (mul_nonneg hs (speed_nonneg _ _)) reference_pos.le,?_,?_⟩
  · rw [le_div_iff₀ reference_pos,Row.left,mul_assoc]
    exact mul_le_mul_of_nonneg_left h.small hs
  · rw [div_le_iff₀ reference_pos,Row.right,mul_assoc]
    exact mul_le_mul_of_nonneg_left h.large hs

theorem block_price (hd : 0 ≤ δ) (hc : 0 ≤ c) (ht : Tag r δ c k)
    (hp : Envelope w r (old ps)) (he : permitted (allowance δ) ps) :
    c*reference*free w ps ≤ bill δ c k r * reference^2 +
      original w ps * (visibility ps.length * drift w ps) := by
  obtain ⟨ha,hl,hu⟩ := weight_bounds hp
  have hn := charge_block hd hc ha hl hu ht hp.floor he
  have hh := reference_pos
  have hb : reference*weight w ps = visibility ps.length^2 * blockSpeed w (old ps) := by
    rw [weight,mul_div_cancel₀ _ hh.ne']
  have hq : c * blockSpeed w (old ps) ≤ c * (r.upper * reference) :=
    mul_le_mul_of_nonneg_left hp.large hc
  have hv : c*free w ps ≤ c*(r.upper*reference) + weight w ps*drift w ps +
      (r.n:ℝ)*6*k*allowance δ := by
    rw [← size_eq hp]
    linarith only [hn,hq]
  have h := mul_le_mul_of_nonneg_left hv hh.le
  rw [mul_add,mul_add,← mul_assoc reference (weight w ps),hb] at h
  unfold bill original allowance at *
  linarith only [h]

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
