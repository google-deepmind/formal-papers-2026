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

public import Papers.quantum_learning_and_measurement.BlockBinary

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From successful binary tests to a Fisher-information lower bound

Choose one parameter compatible with each transcript whenever possible.
Two compatible parameters are close by the explicit binary test. All
choices depend only on the transcript and the claimed accuracy.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Lower

variable {d D κ Ω : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  [Fintype κ] [DecidableEq κ] [Fintype Ω] {β ε : ℝ}

/-- `Learns` is given by `∀ H, Admissible H → Succeeds (p H) (fun y => BinaryClose (s.base H) (Y
y) ε)`. -/
def Learns (s : Split D d) (p : Mat d → Ω → ℝ) (Y : Ω → Mat D) (ε : ℝ) : Prop :=
  ∀ H, Admissible H → Succeeds (p H) (fun y => BinaryClose (s.base H) (Y y) ε)

/-- `scale` is given by `6 * 262144`. -/
def scale : ℝ := 6 * 262144

theorem scale_pos : 0 < scale := by unfold scale; norm_num

omit [Fintype d] [DecidableEq d] [Fintype Ω] in
private theorem choose_feasible (F : Ω → Mat d → Prop) :
    ∃ T : Ω → Mat d, ∀ y H, F y H → F y (T y) := by
  have hx (y : Ω) : ∃ G : Mat d, ∀ H, F y H → F y G := by
    by_cases h : ∃ G, F y G
    · obtain ⟨G, hG⟩ := h
      exact ⟨G, fun _ _ => hG⟩
    · exact ⟨0, fun G hG => (h ⟨G, hG⟩).elim⟩
  exact Classical.axiomOfChoice hx

variable {s : Split D d} {p : Mat d → Ω → ℝ} {Y : Ω → Mat D} {L : ℝ}

omit [Fintype Ω] in
theorem Learns.coordinates (h : Learns s p Y ε) (q : Coordinates d κ)
    (hs : s.DoublesTrace) (hd : Fintype.card D ≤ 3 * Fintype.card d)
    (he : 0 < ε) (hb : scale * ε ≤ 1 / 2) :
    ∃ t, Accurate q p t (scale * ε) := by
  let F := fun (y : Ω) (H : Mat d) =>
    IsSelfAdjoint H ∧ ‖H‖ ≤ scale * ε ∧ BinaryClose (s.base H) (Y y) ε
  obtain ⟨T, ht⟩ := choose_feasible F
  refine ⟨fun y i => pair (q.H i) (T y), ?_⟩
  intro H hh hH
  apply (h H ⟨hh, hH.trans hb⟩).mono
  intro y hy
  obtain ⟨hT, hn, hy'⟩ := ht y H ⟨hh, hH, hy⟩
  simp_rw [← pair_sub]
  rw [parseval_real q (hh.sub hT)]
  have h₀ := mul_pos scale_pos he
  apply (separation s hs h₀ hh hT hH hn hy hy').trans
  have hd' : (Fintype.card D : ℝ) ≤ 3 * (Fintype.card d : ℝ) := by exact_mod_cast hd
  calc
    _ ≤ 2 * (scale * ε) * (3 * (Fintype.card d : ℝ)) * ε := by gcongr
    _ = _ := by unfold scale; ring

/-- A necessary information budget. The output Y can be any matrix-valued
function of the complete record. The test class only probes the final
state obtained using independent maximally entangled inputs. -/
theorem operational [Nonempty d] {q : Coordinates d κ}
    (hp : Regular q p L) (hs : s.DoublesTrace)
    (hd : Fintype.card D ≤ 3 * Fintype.card d)
    (he : 0 < ε) (hb : scale * ε ≤ 1 / 2) (h : Learns s p Y ε) :
    (Fintype.card d : ℝ) ^ 3 < L * (scale * ε) ^ 2 := by
  obtain ⟨t, ht⟩ := h.coordinates q hs hd he hb
  have h₀ := mul_pos scale_pos he
  exact (div_lt_iff₀ (by positivity)).mp (minimax hp h₀ hb ht)

end Lower


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
