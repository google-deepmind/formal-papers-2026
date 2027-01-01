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

public import Papers.quantum_learning_and_measurement.ReceiverCoupledPrice

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A common comparison for all readout blocks
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


/-- `bills` is given by `(rs.map fun r => bill δ c (K r) r).sum`. -/
def bills (δ c : ℝ) (K : Row → ℝ) (rs : List Row) :=
  (rs.map fun r => bill δ c (K r) r).sum

/-- `price` is given by `(visibility r.n * r.upper * limit^(200-r.n))^2`. -/
def price (r : Row) :=
  (visibility r.n * r.upper * limit^(200-r.n))^2

/-- `prices` is given by `(rs.map price).sum`. -/
def prices (rs : List Row) := (rs.map price).sum

variable {δ a c k : ℝ} {w : Fit} {r : Row}
variable {ps : List Sample} {gs : List (List Sample)}
variable {rs : List Row} {K : Row → ℝ}

theorem price_nonneg (rs : List Row) : 0 ≤ prices rs := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih => exact add_nonneg (sq_nonneg _) ih

theorem block_sum (hd : 0 ≤ δ) (hc : 0 ≤ c)
    (ht : ∀ r ∈ rs, Tag r δ c (K r))
    (hp : List.Forall₂ (Envelope w) rs (grouped gs))
    (he : permitted (allowance δ) gs.flatten) :
    c*reference*free w gs.flatten ≤ bills δ c K rs * reference^2 + offset w gs := by
  induction gs generalizing rs with
  | nil =>
    cases hp
    simp [free,bills,offset]
  | cons ps gs ih =>
    cases hp with
    | @cons r _ rs _ h hs =>
      have hv := block_price hd hc (ht r List.mem_cons_self) h
        (permissible_block he List.mem_cons_self)
      have hj := ih (fun b hb => ht b (List.mem_cons_of_mem r hb)) hs
        (fun p hm => he p (List.mem_append_right _ hm))
      have hm : free w (ps::gs).flatten = free w ps + free w gs.flatten := by
        simp only [free,List.flatten_cons,List.map_append,List.sum_append]
      have hb : bills δ c K (r::rs) = bill δ c (K r) r + bills δ c K rs := rfl
      have ho : offset w (ps::gs) = original w ps * (visibility ps.length * drift w ps) +
          offset w gs := rfl
      rw [hm,hb,ho]
      linarith only [hj,hv]

theorem common_bound (hd : 0 ≤ δ) (hc : 0 ≤ c) (ht : ∀ r ∈ rs, Tag r δ c (K r))
    (hcst : bills δ c K rs < low ^ 2)
    (hp : List.Forall₂ (Envelope w) rs (grouped gs))
    (he : permitted (allowance δ) gs.flatten) :
    c*reference*free w gs.flatten < total w gs := by
  have hn := mul_lt_mul_of_pos_right hcst (pow_pos reference_pos 2)
  rw [← mul_pow] at hn
  exact lt_of_le_of_lt (block_sum hd hc ht hp he)
    (add_lt_add_left (hn.trans_le (five_lower w)) _)

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
