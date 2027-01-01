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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewNorm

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

lemma survival_nonneg {p : Ω → ℝ} (hp : ∀ z, 0 ≤ p z) (depth : Ω → ℕ) (i : ℕ) :
    0 ≤ survival p depth i := by
  refine sum_nonneg fun z _ => ?_
  split
  · exact hp _
  · exact le_rfl

theorem later (h : Readout V depth H) (s : Surface V f D) (v : E)
    (hk : 0 < k) (hkb : k ≤ b) (n : ℕ) :
    √(part H f v (n+k) k) ≤ √(allInfo V f D v b) / k *
      (gain (base H (f 0)) depth (n+k) - gain (base H (f 0)) depth n) := by
  have hq := h.nonneg s
  have hp := survival_nonneg hq depth (n+k)
  have ht := group_cost hq depth n k
  calc
    _ ≤ √(survival (base H (f 0)) depth (n+k) * allInfo V f D v b) :=
      Real.sqrt_le_sqrt ((h.group_bound s v (n+k) k).trans
        (mul_le_mul_of_nonneg_left (increasing s v hkb) hp))
    _ = √(allInfo V f D v b) / k * (k * √(survival (base H (f 0)) depth (n+k))) := by
      rw [Real.sqrt_mul hp]
      have hk' : (0:ℝ) < k := by positivity
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr ht) (by positivity)

theorem groups (h : Readout V depth H) (s : Surface V f D) (v : E)
    (hk : 0 < k) (hkb : k ≤ b) (n : ℕ) :
    √(part H f v 0 (n*k+k)) ≤ √(part H f v 0 k) +
      √(allInfo V f D v b) / k * gain (base H (f 0)) depth (n*k) := by
  induction n with
  | zero => simp [gain]
  | succ n ih =>
    rw [Nat.succ_mul]
    refine (adjacent h s v (n*k+k) k).trans ?_
    exact (add_le_add ih (later h s v hk hkb (n*k))).trans_eq (by ring)

theorem decompose (h : Readout V depth H) (s : Surface V f D) (v : E)
    (hk : 0 < k) (hkb : k ≤ b) (hl : ∀ i, depth i ≤ m) :
    √(earned (record H f) v) ≤ √(part H f v 0 k) +
      √(allInfo V f D v b) / k * gain (base H (f 0)) depth m := by
  have hm : m ≤ m*k := Nat.le_mul_of_pos_right m hk
  have hh := groups h s v hk hkb m
  rw [enough hl hm] at hh
  rw [part_total h s v (fun z => (hl z).trans (hm.trans (Nat.le_add_right _ k)))]
  exact hh

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
