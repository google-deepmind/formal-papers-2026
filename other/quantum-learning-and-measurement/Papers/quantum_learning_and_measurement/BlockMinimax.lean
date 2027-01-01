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

public import Papers.quantum_learning_and_measurement.BlockClipped
public import Papers.quantum_learning_and_measurement.BlockScales
public import Papers.quantum_learning_and_measurement.BlockReindex

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Minimax estimation lower bound from classical information

A direct proof for uniform constant-probability accuracy on a Hermitian
operator-norm ball. The construction is deterministic. Integrating on a
small cube after the resolvent chart avoids any tail bound on a prior.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Lower

variable {d κ Ω : Type*} [Fintype d] [DecidableEq d] [Fintype κ] [DecidableEq κ] [Fintype Ω]
  {q : Coordinates d κ} {p : Mat d → Ω → ℝ} {L β : ℝ} {t : Ω → κ → ℝ}

/-- `Accurate` is given by `∀ H : Mat d, IsSelfAdjoint H → ‖H‖ ≤ β → Succeeds (p H) fun y => ∑ i,
(pair (q.H i) H - t y i) ^ 2 ≤ Fintype.card d * β ^ 2 / 262144`. -/
def Accurate (q : Coordinates d κ) (p : Mat d → Ω → ℝ) (t : Ω → κ → ℝ) (β : ℝ) : Prop :=
  ∀ H : Mat d, IsSelfAdjoint H → ‖H‖ ≤ β → Succeeds (p H) fun y =>
    ∑ i, (pair (q.H i) H - t y i) ^ 2 ≤ Fintype.card d * β ^ 2 / 262144

variable [Nonempty d]

theorem Accurate.divergence (ha : Accurate q p t β) (hp : Regular q p L)
    (hb : 0 < β) (hb' : β ≤ 1 / 2) (hl : L ≤ (Fintype.card d : ℝ) ^ 3 / β ^ 2)
    (x : κ → ℝ) (hx : ∀ i, |x i| ≤ radius (Fintype.card d)) :
    3 * β * Fintype.card κ / 16 ≤
      Lower.divergence (bias q p t β (width β (Fintype.card d))) x := by
  have hn : 0 < (Fintype.card d : ℝ) := by positivity
  have ht := width_pos hb hn
  obtain ⟨e, he, hi⟩ := hp.local_info (model q β x)
    (chart_admissible (assemble_self q x) hb.le hb')
  have hs : Succeeds (p (model q β x)) (fun y =>
      ∑ i, residual q t β x y i ^ 2 ≤ Fintype.card κ * width β (Fintype.card d) ^ 2 / 4) := by
    apply (ha (model q β x) (chart_self _ _) (chart_bound (assemble_self q x) hb.le)).mono
    intro y hy
    rw [card_real q, width_sq hn]
    exact hy.trans (by ring_nf; exact le_rfl)
  have hm := main_lower q p t hb ht x (cube_size q x hx) he hs
  have h := score_lower q p t β ht.le x hp.smooth he (factor β (Fintype.card d))
  rw [card_real q] at h
  have hc := young_constant hn hb (hi.trans hl) h
  rw [bias_divergence q p t β ht hp.smooth]
  rw [← card_real q] at hc
  linarith only [hm, hc]

/-- A uniform estimate of the d² Hermitian coordinates with squared error
at most d β² / 262144 on at least half the transcripts forces information
strictly larger than d³ / β² somewhere on the physical family. -/
theorem minimax (hp : Regular q p L) (hb : 0 < β) (hb' : β ≤ 1 / 2)
    (ha : Accurate q p t β) : (Fintype.card d : ℝ) ^ 3 / β ^ 2 < L := by
  by_contra! hl
  have hn : 0 < (Fintype.card d : ℝ) := by positivity
  have hκ : 0 < Fintype.card κ := by rw [q.size]; positivity
  let : Nonempty κ := Fintype.card_pos_iff.mp hκ
  let τ := width β (Fintype.card d)
  have ht : 0 < τ := width_pos hb hn
  have hf := bias_smooth q p t β τ hp.smooth
  have hu (i : κ) (x : κ → ℝ) :
      |bias q p t β τ i x| ≤ β / 8 * radius (Fintype.card d) := by
    rw [← boundary]
    exact bias_bound q p t β ht.le hp hb.le hb' i x
  have hc := cube_bound_any hf (radius_pos hn) hu (ha.divergence hp hb hb' hl)
  have hpos : 0 < β * (Fintype.card κ : ℝ) := by positivity
  linarith only [hc, hpos]

end Lower


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
