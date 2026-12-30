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

public import Papers.quantum_learning_and_measurement.ReceiverRefined
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The least favorable fit on the plane
-/

noncomputable section
namespace QuantumLearning.Receiver

open Set

theorem compact_window (c : Fit) (r : ℝ) : IsCompact {w : Fit | Window c r w} := by
  have he : {w : Fit | Window c r w} =
      Icc (c.1-r) (c.1+r) ×ˢ Icc (c.2-r) (c.2+r) := by
    ext w
    simp only [mem_ofPred_eq,Window,mem_prod,mem_Icc,abs_le]
    constructor <;> rintro ⟨⟨ha,hb⟩,hc,hd⟩ <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,
        by linarith⟩
  rw [he]
  exact isCompact_Icc.prod isCompact_Icc

theorem captured_min {Q : Fit → ℝ} {c : Fit} {r u : ℝ}
    (hq : Continuous Q) (hr : 0 ≤ r) (hc : Q c ≤ u)
    (ho : ∀ w, ¬Inside c r w → u < Q w) :
    ∃ w, Inside c r w ∧ ∀ v, Q w ≤ Q v := by
  have h0 : Window c r c := by simp [Window,hr]
  obtain ⟨w,_,hm⟩ := (compact_window c r).exists_isMinOn ⟨c,h0⟩ hq.continuousOn
  have hu : Q w ≤ u := (hm h0).trans hc
  refine ⟨w,Classical.byContradiction fun h => (ho w h).not_ge hu,fun v => ?_⟩
  by_cases h : Inside c r v
  · exact hm h.closed
  · exact hu.trans (ho v h).le

theorem continuous_length (p : Point) : Continuous p.length :=
  Continuous.sqrt (((continuous_const.sub continuous_fst).pow 2).add
    ((continuous_const.sub continuous_snd).pow 2))

theorem continuous_panel (p : Panel) : Continuous (fun w => panelSpeed w p) :=
  ((continuous_length p.a).add (continuous_const.mul (continuous_length p.b))).add
    (continuous_length p.c)

theorem continuous_block (ps : List Panel) : Continuous (fun w => blockSpeed w ps) := by
  induction ps with
  | nil => exact continuous_const
  | cons p ps ih =>
    simp only [blockSpeed,List.map_cons,List.sum_cons]
    exact (continuous_panel p).add ih

theorem continuous_price (gs : List (List Panel)) : Continuous (fun w => planValue w gs) := by
  induction gs with
  | nil => exact continuous_const
  | cons g gs ih =>
    simp only [planValue,List.map_cons,List.sum_cons]
    exact ((continuous_const.mul (continuous_block g)).pow 2).add ih

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
