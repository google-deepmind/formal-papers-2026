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

public import Papers.quantum_learning_and_measurement.ReceiverStabilityReport

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The same panel boundaries after changing the waveform
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


variable {law : Rule} {q : Fit} {ps : List Sample} {gs : List (List Sample)} {ε : ℝ}
variable {f g : Direction → ℝ → ℝ} {s t : ℝ}

theorem old_length (ps : List Sample) : (old ps).length = ps.length := List.length_map Sample.old

theorem grouped_lengths (gs : List (List Sample)) :
    (grouped gs).map List.length = gs.map List.length := by
  simp [grouped,Function.comp_def,old_length]

theorem lift_partition {ys : List (List Panel)} (h : old ps = ys.flatten) :
    ∃ gs, gs.flatten = ps ∧ grouped gs = ys := by
  induction ys generalizing ps with
  | nil =>
    have hp : ps = [] := List.map_eq_nil_iff.mp h
    exact ⟨[],hp.symm,rfl⟩
  | cons y ys ih =>
    obtain ⟨v,w,hp,hy,hw⟩ := List.map_eq_append_iff.mp h
    obtain ⟨gs,hg,hh⟩ := ih hw
    refine ⟨v::gs,by rw [List.flatten_cons,hg,← hp],?_⟩
    change old v :: grouped gs = y :: ys
    rw [hh,show old v = y from hy]

theorem selected_groups (h : old ps = template) :
    ∃ gs, gs.flatten = ps ∧ grouped gs = selected :=
  lift_partition (h.trans selected_inputs.symm)

theorem selected_sizes (h : grouped gs = selected) :
    gs.map List.length = [46,38,33,37,46] := by
  rw [← grouped_lengths,h,selected_lengths]

theorem total_length (h : old ps = template) : ps.length = 200 := by
  obtain ⟨gs,rfl,hg⟩ := selected_groups h
  rw [List.length_flatten,selected_sizes hg]
  rfl

theorem permissible_block (h : permitted ε gs.flatten) (hp : ps ∈ gs) : permitted ε ps :=
  fun p hh => h p (List.mem_flatten.mpr ⟨ps,hp,hh⟩)

theorem block_length (hg : grouped gs = selected) (hp : ps ∈ gs) : 33 ≤ ps.length := by
  have h : ps.length ∈ gs.map List.length := List.mem_map.mpr ⟨ps,hp,rfl⟩
  rw [selected_sizes hg] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  omega

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
