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

public import Papers.quantum_learning_and_measurement.ReceiverStabilityControls

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A physical five-sign report with its derivative in all parameter directions
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


variable {law : Rule} {q : Fit} {ps : List Sample} {gs : List (List Sample)} {ε : ℝ}
variable {f g : Direction → ℝ → ℝ} {s t : ℝ}

theorem matched (w q : Fit) (hg : Proper (grouped gs)) (h : permitted ε gs.flatten) (a c : ℝ) :
    ∃ f, Survey (prescribed w) q gs f (a^2*noise w gs + c^2) ∧
      ∀ d, f d 0 = c ∧ HasDerivAt (f d) (a*slope w q gs d) 0 := by
  induction gs generalizing c with
  | nil =>
    refine ⟨fun _ _ => c,?_,fun d => ⟨rfl,?_⟩⟩
    · simp only [noise, List.map_nil, List.sum_nil, mul_zero, zero_add]
      exact Survey.done _
    · simp only [slope,grouped,influence,offset,List.map_nil,List.sum_nil,mul_zero,add_zero]
      exact hasDerivAt_const _ _
  | cons ps gs ih =>
    have hp : ps ≠ [] := by
      intro he
      exact hg (old ps) List.mem_cons_self (by rw [he]; rfl)
    have ht : Proper (grouped gs) :=
      fun p hm => hg p (List.mem_cons_of_mem (old ps) hm)
    have hv := permissible_block h List.mem_cons_self
    have hs : permitted ε gs.flatten := fun p hm => h p (List.mem_append_right _ hm)
    let e := a*coeff w ps
    obtain ⟨f,hf,hdf⟩ := ih ht hs (c+e)
    obtain ⟨g,hg',hdg⟩ := ih ht hs (c-e)
    have hr := Survey.read hp (retained w q ps) hf hg'
    have he : (a^2*noise w gs+(c+e)^2 + (a^2*noise w gs+(c-e)^2))/2 =
        a^2*noise w (ps::gs)+c^2 := by
      simp only [e,noise,List.map_cons,List.sum_cons]; ring
    rw [he] at hr
    refine ⟨_,hr,fun d => ⟨?_,?_⟩⟩
    · simp only [signMean,mul_zero,Real.sin_zero,(hdf d).1,(hdg d).1]
      ring
    · have hd := sign_response (v := transmission ps)
        (y := adjusted w q ps d) (hdf d).2 (hdg d).2
      rw [(hdf d).1,(hdg d).1] at hd
      rw [slope_step w q d ps hv gs]
      convert hd using 1
      unfold e
      ring

theorem offset_only {w : Fit} (hw : Window storeFit.center storedRadius w)
    (hm : ∀ v, planValue w selected ≤ planValue v selected)
    (hg : grouped gs = selected) (q : Fit) (d : Direction) :
    slope w q gs d = d.signal * (planValue w selected + offset w gs) := by
  rw [slope,hg,calibrated_score hw hm]
  simp only [shift,mul_add]

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
