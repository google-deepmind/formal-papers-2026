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

public import Papers.quantum_learning_and_measurement.StopBridgeRemainder

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

namespace Budget
variable {x c : ℝ} {t₀ b₀ B₀ : ℕ}


lemma log_allowance_lower (h : Large m) : center m - 2 ≤ Real.log (allowance m) / 4 := by
  have hh := Real.log_le_log (div_pos h.scale_pos (by norm_num)) h.lower
  rw [Real.log_div h.scale_pos.ne' (by norm_num),logScale_log h.positive h.log_pos] at hh
  have he : Real.log 128 ≤ 7 := by
    rw [show (128:ℝ) = 2^7 by norm_num,Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  unfold center
  linarith

lemma initial_lower (h : Large m) :
    (center m - 130) * ((m:ℝ) + allowance m) ≤ phi (allowance m) - 64 * (allowance m:ℝ) := by
  have hh := mul_le_mul_of_nonneg_right (log_allowance_lower h) h.allowance_pos.le
  have he := mul_le_mul_of_nonneg_right (center_le h.log_pos) h.real_pos.le
  have hs := h.lower
  rw [logScale] at hs
  rw [phi]
  linarith [h.real_pos]

lemma physical_ratio (h : Large m) (ht : Allowed m (allowance m) t) :
    center m - 130 ≤ (funded m).value t (start m) / t.declared := by
  have hd := h.real_pos.trans_le ht.whole.declared
  have hv := Allowed.nonneg (s:=start m) ht m
  have hh := (initial_lower h).trans (funded_lower h ht)
  refine le_trans ?_ (div_le_div_of_nonneg_left hv hd ht.cost)
  exact (le_div_iff₀ (hd.trans_le ht.cost)).mpr hh

theorem hard_lower (h : Large m) (ht : Allowed m (allowance m) t) :
    center m - 130 ≤ t.ratio :=
  (physical_ratio h ht).trans (div_le_div_of_nonneg_right
    (Policy.lower (Allowed.valid (s:=start m) ht m)) t.declared_nonneg)

theorem physical (h : Large m) (ht : Allowed m (allowance m) t) :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ) (record : Ω → List ℕ),
      (funded m).Runs t (start m) P ∧ QubitTree t.layout P ∧ Physical t.layout P ∧
      (∀ z, record z ∈ permitted m (allowance m)) ∧
      (∑ z, P z 0 * shortTime (stopState m (start m) (record z))) ≤ 8 * Real.log m / m ∧
      (∑ z, P z 0 * exhausted m (stopState m (start m) (record z))) ≤ 32 / Real.log m ∧
      (∑ z, P z 0 * residual (stopState m (start m) (record z))) ≤ 64 * (allowance m:ℝ) ∧
      center m - 130 ≤ StopFilter.information (observe 1 P) / t.declared := by
  obtain ⟨Ω,f,P,hp⟩ := Policy.realizes (Allowed.valid (s:=start m) ht m)
  obtain ⟨record,hr,he⟩ := terminal_records hp
  rw [ht] at hr
  refine ⟨Ω,f,P,record,hp,hp.qubit,hp.qubit.physical,hr,?_⟩
  rw [he,he,he,hp.information]
  exact ⟨(late_probabilities h ht).1,(late_probabilities h ht).2,
    expected_residual h ht,physical_ratio h ht⟩

end Budget
end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
