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

public import Papers.quantum_learning_and_measurement.DustFieldSample

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Certified root mean squares and relative errors from integer powers
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field.Samples

open Set Filter Topology
open scoped ComplexConjugate

lemma rms_square {f : Row → Point} {xs : List Row} {b : ℤ} {n : ℕ}
    (hs : sumPower f xs = b) (hn : xs.length = n) (hb : 0 ≤ b) :
    (rms f xs)^2 = ((b:ℝ)/conversion^2)/n := by
  rw [rms_eq,hs,hn,Real.sq_sqrt]
  unfold conversion
  positivity

lemma rms_bound {f : Row → Point} {xs : List Row} {b : ℤ} {n : ℕ}
    (hs : sumPower f xs = b) (hn : xs.length = n) (hb : 0 ≤ b)
    (l u : ℝ) (hu : 0 < u)
    (h1 : l ^ 2 < ((b : ℝ) / conversion ^ 2) / n) (h2 : ((b : ℝ) / conversion ^ 2) / n < u ^ 2) :
    l < rms f xs ∧ rms f xs < u := by
  rw [← rms_square hs hn hb] at h1 h2
  exact ⟨lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) h1,lt_of_pow_lt_pow_left₀ 2 hu.le h2⟩

lemma relative_bound {f g : Row → Point} {xs : List Row} {a b : ℤ}
    (hf : sumPower f xs = a) (hg : sumPower g xs = b) (hn : xs.length = 401)
    (ha : 0 ≤ a) (hb : 0 < b) (l u : ℝ) (hu : 0 < u)
    (h1 : l ^ 2 < (a : ℝ) / b) (h2 : (a : ℝ) / b < u ^ 2) :
    l < rms f xs / rms g xs ∧ rms f xs / rms g xs < u := by
  have h : (rms f xs / rms g xs)^2 = (a:ℝ)/b := by
    rw [div_pow,rms_square hf hn ha,rms_square hg hn hb.le]
    unfold conversion
    push_cast
    field_simp
  have hp : 0 ≤ rms f xs / rms g xs := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← h] at h1 h2
  exact ⟨lt_of_pow_lt_pow_left₀ 2 hp h1, lt_of_pow_lt_pow_left₀ 2 hu.le h2⟩

end QuantumLearning.Receiver.Grain.Field.Samples


end

end Papers.quantum_learning_and_measurement
