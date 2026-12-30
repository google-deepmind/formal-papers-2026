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

public import Papers.quantum_learning_and_measurement.ReceiverRemainder

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Differentiability with respect to both nuisance coordinates
-/

noncomputable section
namespace QuantumLearning.Receiver

open GuardedPhase Filter Topology Asymptotics

theorem Point.smooth_norm {p : Point} {w : Fit} (hp : 0 < p.length w) :
    DifferentiableAt ℝ p.length w := by
  have hx : DifferentiableAt ℝ p.dx w :=
    (differentiableAt_const _).sub differentiableAt_fst
  have hy : DifferentiableAt ℝ p.dy w :=
    (differentiableAt_const _).sub differentiableAt_snd
  have hn : p.dx w^2 + p.dy w^2 ≠ 0 := by rw [← p.length_sq]; positivity
  exact ((hx.pow 2).add (hy.pow 2)).sqrt hn

theorem panel_diff {p : Panel} {w : Fit} (h : Separated w p) :
    DifferentiableAt ℝ (fun v => panelSpeed v p) w :=
  ((Point.smooth_norm h.1).add ((Point.smooth_norm h.2.1).const_mul (4:ℝ))).add
    (Point.smooth_norm h.2.2)

theorem block_diff {ps : List Panel} {w : Fit} (h : ∀ p ∈ ps, Separated w p) :
    DifferentiableAt ℝ (fun v => blockSpeed v ps) w := by
  induction ps with
  | nil => exact differentiableAt_const _
  | cons p ps ih =>
    simp only [blockSpeed,List.map_cons,List.sum_cons]
    exact (panel_diff (h p List.mem_cons_self)).add
      (ih (fun q hq => h q (List.mem_cons_of_mem p hq)))

theorem plan_diff {gs : List (List Panel)} {w : Fit} (h : ∀ p ∈ gs.flatten, Separated w p) :
    DifferentiableAt ℝ (fun v => planValue v gs) w := by
  induction gs with
  | nil => exact differentiableAt_const _
  | cons ps gs ih =>
    simp only [List.flatten_cons,List.mem_append] at h
    simp only [planValue,List.map_cons,List.sum_cons]
    have hb := block_diff (ps := ps) (fun p hp => h p (.inl hp))
    exact ((hb.const_mul (visibility ps.length)).pow 2).add (ih (fun p hp => h p (.inr hp)))

theorem stored_diff {w : Fit} (hw : Window storeFit.center storedRadius w) :
    DifferentiableAt ℝ (fun v => Real.sqrt (planValue v selected)) w := by
  have hs : ∀ p ∈ selected.flatten, Separated w p := by
    rw [selected_inputs]
    exact stored_separation hw
  exact (plan_diff hs).sqrt (selected_pos w).ne'

theorem fixed_diff {w : Fit} (hw : Window protectedFit.center protectedRadius w)
    (b : Step → ℝ) : DifferentiableAt ℝ (atSettings b) w := by
  rw [show atSettings b = fun v => ∑ i, demand v i * efficiency b i from
    funext (sum_efficiency b)]
  apply DifferentiableAt.fun_sum
  intro i _
  exact (panel_diff (guard_nonzero hw i)).mul (differentiableAt_const _)

theorem protected_derivative {w : Fit} (hw : Window protectedFit.center protectedRadius w) :
    HasFDerivAt fullSlope (fderiv ℝ (atSettings (choiceAt w)) w) w := by
  have ha := (fixed_diff hw (choiceAt w)).hasFDerivAt.isLittleO
  have hb := (fixed_remainder hw).add ha
  have he : atSettings (choiceAt w) w = fullSlope w := (choice_spec w).2
  apply HasFDerivAt.of_isLittleO
  exact hb.congr (fun v => by rw [he]; abel) (fun _ => rfl)

theorem protected_diff {w : Fit} (hw : Window protectedFit.center protectedRadius w) :
    DifferentiableAt ℝ fullSlope w := (protected_derivative hw).differentiableAt

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
