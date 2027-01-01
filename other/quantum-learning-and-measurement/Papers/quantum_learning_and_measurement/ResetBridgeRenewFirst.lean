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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewShort

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge
open Precision Dyadic

variable {A Ω : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Mat A}
  {D : E →L[ℝ] Mat A} {v : E}
variable {depth : Ω → ℕ} {H : ∀ z, Mat (Fin (depth z) → A)}

/-- `part` is given by `∑ z, shift H f v n k z ^ 2 / base H (f 0) z`. -/
def part {depth : Ω → ℕ} (H : ∀ z, Mat (Fin (depth z) → A)) (f : E → Mat A)
    (v : E) (n k : ℕ) := ∑ z, shift H f v n k z ^ 2 / base H (f 0) z

omit [Nonempty A] in
lemma part_nonneg (h : Readout V depth H) (s : Surface V f D) (v : E) (n k : ℕ) :
    0 ≤ part H f v n k :=
  sum_nonneg fun z _ => div_nonneg (sq_nonneg _) (h.nonneg s z)

omit [Nonempty A] in
lemma part_total (h : Readout V depth H) (s : Surface V f D) (v : E) (hl : ∀ z, depth z ≤ n) :
    earned (record H f) v = part H f v 0 n := by
  rw [earned,((record_law h s).smooth v).information,part]
  refine sum_congr rfl fun z _ => ?_
  rw [record_eq v (hl z),variation_zero,shift]

theorem initial_credit (h : Readout V depth H) (s : Surface V f D)
    (hl : ∀ z, 0 < depth z) (hk : 0 < k) (v : E) (b : ℕ) :
    ((b:ℝ)-k+1) * part H f v 0 k ≤ mean (base H (f 0)) depth * allInfo V f D v b := by
  obtain ⟨G,hg,he,hy⟩ := short_readout h s k v
  have hi := repeat_bound hg s (fun i => lt_min (hl i) hk)
    (fun _ => min_le_right _ _) v b
  have hf : earned (record G f) v = part H f v 0 k := by
    rw [earned,((record_law hg s).smooth v).information,hy,part]
    refine sum_congr rfl fun i _ => ?_
    rw [variation_zero,shift]
  rw [hf,he] at hi
  refine hi.trans (mul_le_mul_of_nonneg_right ?_ (J_nonneg s v b))
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (min_le_left _ _)) (h.nonneg s i)

theorem initial (h : Readout V depth H) (s : Surface V f D)
    (hl : ∀ z, 0 < depth z) (v : E) (hb : 0 < b) (hk : k = (b + 1) / 2) :
    part H f v 0 k ≤ allInfo V f D v b / b * (2 * mean (base H (f 0)) depth) := by
  have hi := initial_credit h s hl (by omega : 0 < k) v b
  have hk' : 2*(k:ℝ) ≤ (b:ℝ)+1 := by exact_mod_cast (by omega : 2*k ≤ b+1)
  have hr := mul_le_mul_of_nonneg_right hk' (part_nonneg h s v 0 k)
  have hb' : (0:ℝ) < b := by positivity
  field_simp
  linarith only [hi,hr,part_nonneg h s v 0 k]

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
