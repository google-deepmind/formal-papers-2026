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

public import Papers.quantum_learning_and_measurement.ReceiverLimitSum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A signed bound for the slope change in each of the five blocks
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


/-- `count` is given by `if r.n = 46 then 100000-275*99999 else 600000*(r.n:ℤ)`. -/
def count (r : Row) : ℤ :=
  if r.n = 46 then 100000-275*99999 else 600000*(r.n:ℤ)

/-- `toll` is given by `(count r:ℝ)/100000`. -/
def toll (r : Row) := (count r:ℝ)/100000

/-- `extra` is given by `if r.n = 46 then r.left * toll r else r.right * toll r`. -/
def extra (r : Row) := if r.n = 46 then r.left * toll r else r.right * toll r

/-- `portion` is given by `(visibility r.n * r.lower / limit^r.n)^2`. -/
def portion (r : Row) := (visibility r.n * r.lower / limit^r.n)^2

variable {δ : ℝ} {w : Fit} {p : Pulse} {t : Tick}
variable {ps : List Pulse} {xs : List (List Pulse)} {r : Row} {rs : List Row}

theorem toll_price {a : ℝ} (hl : r.left ≤ a) (hu : a ≤ r.right) :
    a * toll r ≤ extra r := by
  by_cases hn : r.n = 46
  · rw [extra,ite_eq_left hn]
    exact mul_le_mul_of_nonpos_right hl (by norm_num [toll,count,hn])
  · rw [extra,ite_eq_right hn]
    apply mul_le_mul_of_nonneg_right hu
    rw [toll, count, ite_eq_right hn]
    positivity

theorem slope_cost (hw : Window storeFit.center storedRadius w)
    (hd : 0 ≤ δ) (h : ps.all Pulse.valid = true)
    (hp : Envelope w r (old (field δ ps))) (hc : sumCost ps = count r) :
    original w (field δ ps) * (visibility (field δ ps).length * drift w (field δ ps)) ≤
      δ/1200*extra r*reference^2 := by
  obtain ⟨ha,hl,hu⟩ := weight_bounds hp
  have he := charge_all hw hd h
  rw [hc] at he
  have hf := mul_le_mul_of_nonneg_left he ha
  have hi := toll_price hl hu
  have hj : weight w (field δ ps) * drift w (field δ ps) ≤ allowance δ * extra r := by
    unfold toll at hi
    linarith only [hf,mul_le_mul_of_nonneg_left hi (allowance_nonneg hd)]
  have hr := reference_pos
  have hk : reference * weight w (field δ ps) =
      visibility (field δ ps).length ^ 2 * blockSpeed w (old (field δ ps)) := by
    rw [weight,mul_div_cancel₀ _ hr.ne']
  have hz := mul_le_mul_of_nonneg_left hj hr.le
  rw [← mul_assoc,hk] at hz
  unfold allowance at hz
  unfold original
  linarith only [hz]

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
