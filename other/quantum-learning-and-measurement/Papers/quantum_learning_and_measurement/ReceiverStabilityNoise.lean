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

public import Papers.quantum_learning_and_measurement.ReceiverStabilityRatio

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Reweighting the signs bounds the change in variance
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


variable {law : Rule} {q : Fit} {ps : List Sample} {gs : List (List Sample)} {ε : ℝ}
variable {f g : Direction → ℝ → ℝ} {s t : ℝ}

/-- `original` is given by `visibility ps.length * blockSpeed w (old ps)`. -/
def original (w : Fit) (ps : List Sample) :=
  visibility ps.length * blockSpeed w (old ps)

/-- `coeff` is given by `original w ps / ratio ps`. -/
def coeff (w : Fit) (ps : List Sample) := original w ps / ratio ps

/-- `noise` is given by `(gs.map fun ps => coeff w ps ^ 2).sum`. -/
def noise (w : Fit) (gs : List (List Sample)) := (gs.map fun ps => coeff w ps ^ 2).sum

theorem reweight (h : permitted ε ps) (w : Fit) :
    coeff w ps * transmission ps = visibility ps.length ^ 2 * blockSpeed w (old ps) := by
  have hn := ratio_pos h
  rw [transmit,coeff,original]
  field_simp

theorem block_penalty (hg : grouped gs = selected) (h : permitted ε gs.flatten)
    (hp : ps ∈ gs) : ratio gs.flatten ≤ penalty * ratio ps := by
  obtain ⟨xs,hx,hl,he⟩ := outside h hp
  have hs : gs.flatten.length = 200 := by
    rw [List.length_flatten,selected_sizes hg]
    rfl
  have hs' := block_length hg hp
  have hu := pow_le_pow_right₀ limit_ge (show xs.length ≤ 167 by omega)
  rw [he]
  exact mul_le_mul_of_nonneg_right ((ratio_ceiling hx).trans hu)
    (ratio_pos (permissible_block h hp)).le

theorem noise_bound (w : Fit) {a b : ℝ} (ha : 0 ≤ a)
    (h : permitted ε gs.flatten) (hu : ∀ ps ∈ gs, a ≤ b * ratio ps) :
    noise w gs * a^2 ≤ planValue w (grouped gs) * b^2 := by
  induction gs with
  | nil => simp [noise,planValue,grouped]
  | cons ps gs ih =>
    have hn := ratio_pos (permissible_block h List.mem_cons_self)
    have ht : permitted ε gs.flatten :=
      fun p hp => h p (List.mem_append_right _ hp)
    have he : noise w (ps::gs) = coeff w ps ^ 2 + noise w gs := rfl
    have hi : planValue w (grouped (ps::gs)) = original w ps ^ 2 + planValue w (grouped gs) := by
      simp only [planValue,grouped,original,List.map_cons,List.sum_cons,old_length]
    rw [he,hi,add_mul,add_mul]
    refine add_le_add ?_ (ih ht (fun p hp => hu p (List.mem_cons_of_mem ps hp)))
    have hk := pow_le_pow_left₀ ha (hu ps List.mem_cons_self) 2
    rw [coeff,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc,← mul_pow b]
    exact mul_le_mul_of_nonneg_left hk (sq_nonneg _)

theorem five_noise (w : Fit) (hg : grouped gs = selected) (h : permitted ε gs.flatten) :
    noise w gs * ratio gs.flatten ^ 2 ≤ planValue w selected * penalty^2 := by
  have ht := noise_bound w (ratio_pos h).le h
    (fun _ hm => block_penalty hg h hm)
  rwa [hg] at ht

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
