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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionOptimal
public import Papers.quantum_learning_and_measurement.ReceiverLosslessTable
public import Papers.quantum_learning_and_measurement.ReceiverDirectional

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A uniform lower bound on the distance to any constant background
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


theorem speed_nonneg (w : Fit) (ps : List Panel) : 0 ≤ blockSpeed w ps := by
  unfold blockSpeed
  apply List.sum_nonneg
  intro x hx
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
  exact add_nonneg (add_nonneg (p.a.length_nonneg w)
    (mul_nonneg (by norm_num) (p.b.length_nonneg w))) (p.c.length_nonneg w)

theorem lossless_probe {f : Direction → ℝ → ℝ} {s : ℝ} {cap : ℕ} {ps : List Panel}
    (h : Lossless cap ps f s) (w : Fit) : Certified ((blockSpeed w ps)^2) (f (probe w)) s := by
  induction h with
  | done _ a => exact ⟨by dsimp; linarith,0,hasDerivAt_const _ _,by simp⟩
  | coin h0 h1 _ _ l r =>
    exact l.mix r (sq_nonneg _) h0 h1
  | @read p ps y _ _ _ _ _ _ sett _ _ l r =>
    apply (l.sign r (sq_nonneg _)).weaken
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (settings_sup sett w) 2
    rw [sq_abs] at h1
    have he : blockSpeed w (p++ps) = blockSpeed w p + blockSpeed w ps := by
      simp only [blockSpeed,List.map_append,List.sum_append]
    rw [one_mul,he]
    nlinarith only [h1,mul_nonneg (speed_nonneg w p) (speed_nonneg w ps)]

theorem all_offsets (w : Fit) :
    (56794466232088:ℝ)*reference / units16 ≤ blockSpeed w template := by
  obtain ⟨f,s,hr,hs,hz,hp,hb⟩ := any_lossless.lower
  obtain ⟨_,a,hd,h⟩ := lossless_probe hr w
  have he : a = 1 := by simpa [probe] using hd.unique (hs (probe w))
  rw [he,hz,one_pow,zero_pow (by decide : 2 ≠ 0),sub_zero] at h
  apply le_of_sq_le_sq _ (speed_nonneg _ _)
  apply le_trans _ ((div_le_iff₀ hp).mpr (by linarith only [h]) :
    1/s ≤ (blockSpeed w template)^2)
  simpa only [precisionAt,Nat.cast_ofNat] using hb

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
