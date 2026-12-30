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

public import Papers.quantum_learning_and_measurement.ReceiverInfluence

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A calibrated sum of five signs at the minimizing fit
-/

noncomputable section
namespace QuantumLearning.Receiver

theorem aligned_settings (w : Fit) (ps : List Panel) :
    Settings ps (fun d => alignedRate w d ps) := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    simp only [alignedRate,List.map_cons,List.sum_cons]
    exact .cons (directions w p) ih

theorem matched_sign (w : Fit) {gs : List (List Panel)} (hg : Proper gs) (a c : ℝ) :
    ∃ f, Timed (99/100) gs f (a^2*planValue w gs + c^2) ∧
      ∀ d, f d 0 = c ∧ HasDerivAt (f d) (a*influence w d gs) 0 := by
  induction gs generalizing c with
  | nil =>
    refine ⟨fun _ _ => c,?_,fun d => ⟨rfl,?_⟩⟩
    · simp only [planValue, List.map_nil, List.sum_nil, mul_zero, zero_add]
      exact Timed.done _
    · simp only [influence,List.map_nil,List.sum_nil,mul_zero]
      exact hasDerivAt_const _ _
  | cons ps gs ih =>
    have hp := hg ps List.mem_cons_self
    have ht : Proper gs := fun p hm => hg p (List.mem_cons_of_mem ps hm)
    let e := a*(visibility ps.length*blockSpeed w ps)
    obtain ⟨f,hf,hdf⟩ := ih ht (c+e)
    obtain ⟨g,hg',hdg⟩ := ih ht (c-e)
    have hr := Timed.read hp (aligned_settings w ps) hf hg'
    have he : (a^2*planValue w gs+(c+e)^2 +
        (a^2*planValue w gs+(c-e)^2))/2 = a^2*planValue w (ps::gs)+c^2 := by
      simp only [e,planValue,List.map_cons,List.sum_cons]; ring
    rw [he] at hr
    refine ⟨_,hr,fun d => ⟨?_,?_⟩⟩
    · simp only [signMean,mul_zero,Real.sin_zero,(hdf d).1,(hdg d).1]
      ring
    · have hd := sign_response (v := (99/100:ℝ)^ps.length)
        (y := alignedRate w d ps) (hdf d).2 (hdg d).2
      rw [(hdf d).1,(hdg d).1] at hd
      convert hd using 1
      simp only [influence,List.map_cons,List.sum_cons,e,visibility]
      ring

theorem five_attained {w : Fit} (hw : Window storeFit.center storedRadius w)
    (hm : ∀ v, planValue w selected ≤ planValue v selected) :
    ∃ f, Five f (1 / planValue w selected) ∧ Selective f 1 ∧ ∀ d, f d 0 = 0 := by
  have hq := selected_pos w
  obtain ⟨f,hf,hd⟩ := matched_sign w selected_proper (1 / planValue w selected) 0
  have he : (1 / planValue w selected)^2 * planValue w selected + (0:ℝ)^2 =
      1 / planValue w selected := by field_simp; ring
  rw [he] at hf
  refine ⟨f,⟨selected,selected_inputs,selected_lengths,hf⟩,fun d => ?_,fun d => (hd d).1⟩
  have hs := (hd d).2
  rw [calibrated_score hw hm] at hs
  convert hs using 1
  field_simp

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
