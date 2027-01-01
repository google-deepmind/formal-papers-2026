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

public import Papers.quantum_learning_and_measurement.ReceiverAveraging
public import Papers.quantum_learning_and_measurement.ReceiverVisits

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Strict cost of any suboptimal branch at nonzero probability
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- `Caps` is given by `∀ gs, Proper gs → gs.flatten = ps → planValue w gs ≤ u`. -/
def Caps (w : Fit) (ps : List Panel) (u : ℝ) :=
  ∀ gs, Proper gs → gs.flatten = ps → planValue w gs ≤ u

/-- `blockLimit` is given by `(visibility p.length * blockSpeed w p)^2`. -/
def blockLimit (w : Fit) (p : List Panel) := (visibility p.length * blockSpeed w p)^2

variable {w : Fit} {ps p : List Panel} {u s : ℝ} {f : Direction → ℝ → ℝ}
  {gs : List (List Panel)}

theorem Caps.after_read (h : Caps w (p ++ ps) u) (hn : p ≠ []) :
    Caps w ps (u - blockLimit w p) := by
  intro a ha he
  have hh := h (p::a) (by rw [Proper,List.forall_mem_cons]; exact ⟨hn,ha⟩)
    (by rw [List.flatten_cons,he])
  change blockLimit w p + planValue w a ≤ u at hh
  linarith

theorem Caps.cert (h : Caps w ps u) (hf : Report ps f s) :
    0 ≤ u ∧ Certified u (f (probe w)) s := by
  obtain ⟨a,ha,he,hq⟩ := hf.path w
  exact ⟨(plan_nonneg w a).trans (h a ha he),hq.weaken (h a ha he)⟩

theorem sign_charge {y : Direction → ℝ} (hy : Settings p y) (w : Fit) :
    (visibility p.length*y (probe w))^2 ≤ blockLimit w p := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (settings_sup hy w) 2
  rw [sq_abs] at hh
  rw [blockLimit,mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

theorem tail_lt (hh : planValue w (p::gs) < u) :
    planValue w gs < u - blockLimit w p := by
  change blockLimit w p + planValue w gs < u at hh
  linarith

theorem Visits.penalty (h : Visits ps f s gs) (hc : Caps w ps u)
    (hh : planValue w gs < u) :
    ∃ q, 0 ≤ q ∧ q < u ∧ Certified q (f (probe w)) s := by
  induction h generalizing u with
  | done ps c =>
    have hu := (plan_nonneg _ _).trans_lt hh
    exact ⟨0,le_rfl,hu,by dsimp; linarith,0,hasDerivAt_const _ _,by simp⟩
  | left hp hp' _ r ih =>
    obtain ⟨q,hq,hlt,hf⟩ := ih hc hh
    obtain ⟨hu,hg⟩ := hc.cert r
    have hp₀ := hp.le
    have hr := sub_nonneg.mpr hp'
    exact ⟨_,by positivity,strict_random_left hp hp' hlt le_rfl,
      hf.random hg hq hu hp₀ hp'⟩
  | right hp hp' l _ ih =>
    obtain ⟨q,hq,hlt,hg⟩ := ih hc hh
    obtain ⟨hu,hf⟩ := hc.cert l
    have hr := sub_pos.mpr hp'
    exact ⟨_,by positivity,strict_random_right hp hp' le_rfl hlt,
      hf.random hg hu hq hp hp'.le⟩
  | @plus p ps y f g s t gs hn hy _ r ih =>
    have ha := hc.after_read hn
    obtain ⟨q,hq,hlt,hf⟩ := ih ha (tail_lt hh)
    obtain ⟨hr,hg⟩ := ha.cert r
    refine ⟨_,?_,?_,hf.observe (v := visibility p.length) (y := y (probe w)) hg hq hr⟩
    · positivity
    · linarith only [hlt,sign_charge hy w]
  | @minus p ps y f g s t gs hn hy l _ ih =>
    have ha := hc.after_read hn
    obtain ⟨q,hq,hlt,hg⟩ := ih ha (tail_lt hh)
    obtain ⟨hr,hf⟩ := ha.cert l
    refine ⟨_,?_,?_,hf.observe (v := visibility p.length) (y := y (probe w)) hg hr hq⟩
    · positivity
    · linarith only [hlt,sign_charge hy w]

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
