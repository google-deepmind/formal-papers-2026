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

public import Papers.quantum_learning_and_measurement.DustInput

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A uniform norm bound including times between samples
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set

/-- `contained` is given by `decide (|p.x| + |p.y| ≤ 10^27)`. -/
def contained (p : Point) := decide (|p.x| + |p.y| ≤ 10^27)
/-- `containedPanel` is given by `contained p.a && contained p.b && contained p.c`. -/
def containedPanel (p : Panel) := contained p.a && contained p.b && contained p.c

theorem pair_bound {p : Point} (h : contained p = true) : ‖pair p‖ ≤ 10^27 := by
  have hp := of_decide_eq_true h
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_intCast,Complex.norm_intCast]
  exact_mod_cast hp

theorem arc_bound {p : Panel} {t : ℝ} (h : containedPanel p = true) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖arc p t‖ ≤ 6*10^27 := by
  simp only [containedPanel,Bool.and_eq_true] at h
  have ha : |1-t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hb : |1-2*t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hc : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
  have hd : |2*t-1| ≤ 1 := (abs_sub_comm _ _).trans_le hb
  have h1 := mul_le_mul (mul_le_mul ha hb (abs_nonneg _) zero_le_one)
    (pair_bound h.1.1) (norm_nonneg _) (by norm_num)
  have h2 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 4))
    ha (abs_nonneg _) (by norm_num)) (pair_bound h.1.2) (norm_nonneg _) (by norm_num)
  have h3 := mul_le_mul (mul_le_mul hc hd (abs_nonneg _) zero_le_one)
    (pair_bound h.2) (norm_nonneg _) (by norm_num)
  unfold arc
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith only [h1,h2,h3]

theorem wave_bound {ps : List Panel} (hp : ps.all containedPanel = true)
    {t : ℝ} (ht : t ∈ Icc 0 (ps.length : ℝ)) : ‖wave ps t‖ ≤ 6*10^27 := by
  induction ps generalizing t with
  | nil => simp [wave]
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at hp
    rw [wave]
    split
    · exact arc_bound hp.1 ⟨ht.1,by assumption⟩
    · rename_i h
      have he := ht.2
      rw [List.length_cons,Nat.cast_add_one] at he
      have hh : ps ≠ [] := by
        intro hn
        simp only [hn,List.length_nil,Nat.cast_zero,zero_add] at he
        exact h he
      rw [ite_eq_right hh]
      exact ih hp.2 ⟨by linarith,by linarith⟩


theorem all_samples : template.all containedPanel = true := by decide +kernel

/-- `amplitude` is given by `1/10^42`. -/
def amplitude : ℝ := 1/10^42

theorem earth_bound {t : ℝ} (ht : t ∈ Icc 0 finish) : ‖earth t‖ ≤ amplitude := by
  have hv : t/tick ∈ Icc 0 (template.length:ℝ) := by
    rw [template_size]
    unfold tick
    obtain ⟨ht0,h1⟩ := ht
    unfold finish at h1
    exact ⟨by positivity,by norm_num; linarith⟩
  rw [earth,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left (wave_bound all_samples hv) (by positivity))
  norm_num [amplitude]

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
