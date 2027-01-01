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

public import Papers.quantum_learning_and_measurement.ReceiverOneBest

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Strict loss for a positive chance of a premature protected readout
-/

noncomputable section
namespace QuantumLearning.Receiver

theorem Protocol.increase_limit {m n : ℕ} {ps : List Panel} {f : Direction → ℝ → ℝ} {s : ℝ}
    (h : Protocol m ps f s) (hl : m ≤ n) : Protocol n ps f s := by
  induction h with
  | done => exact .done _ _
  | coin ha hb _ _ il ir => exact .coin ha hb il ir
  | measure B hn ht _ ih => exact .measure B hn (ht.trans hl) ih

/-- Positive probability assigned to a proper split or no measurement.
All choices before the first call are independent coins. -/
inductive Early : (Direction → ℝ → ℝ) → ℝ → Prop
  | split {f s} (h : HasCut f s) : Early f s
  | left {f g : Direction → ℝ → ℝ} {s t p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (l : Early f s) (r :
      Protected g t) :
      Early (fun d => mix p (f d) (g d)) (p*s+(1-p)*t)
  | right {f g : Direction → ℝ → ℝ} {s t p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (l : Protected f s) (r :
      Early g t) :
      Early (fun d => mix p (f d) (g d)) (p*s+(1-p)*t)

variable {w : Fit} {f : Direction → ℝ → ℝ} {s : ℝ}

theorem Early.legal (h : Early f s) : Protected f s := by
  induction h with
  | split a => exact a.increase_limit (by decide)
  | left h h' _ r ih => exact .coin h.le h' ih r
  | right h h' l _ ih => exact .coin h h'.le l ih

theorem split_nonneg : 0 ≤ splitPrice := inflate_nonneg farK_pos (Nat.cast_nonneg _)

theorem Early.strict (h : Early f s) (hw : Window protectedFit.center protectedRadius w) :
    ∃ q, 0 ≤ q ∧ q < fullPrice w ∧ Certified q (f (probe w)) s := by
  have hu := fullPrice_nonneg w
  induction h with
  | split a => exact ⟨splitPrice,split_nonneg,split_strict w,cut_shift a hw⟩
  | left hp hp' _ r ih =>
    obtain ⟨q,hq,hlt,hf⟩ := ih
    have hr := sub_nonneg.mpr hp'
    exact ⟨_,by positivity,strict_random_left hp hp' hlt le_rfl,
      hf.random (r.every_bound rfl hw) hq hu hp.le hp'⟩
  | right hp hp' l _ ih =>
    obtain ⟨q,hq,hlt,hg⟩ := ih
    have hr := sub_pos.mpr hp'
    exact ⟨_,by positivity,strict_random_right hp hp' le_rfl hlt,
      (l.every_bound rfl hw).random hg hu hq hp hp'.le⟩

theorem only_one (h : Early f s) (hd : Selective f 1) :
    1 / (s - f (residual protectedFit) 0^2) < best Protected protectedFit := by
  obtain ⟨_,hw,_,_,_,_,he⟩ := protected_exact
  obtain ⟨_,_,hlt,hc⟩ := h.strict hw.closed
  rw [he]
  exact strict_report protectedFit (h.legal.nominal _ _) hc hd hlt

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
