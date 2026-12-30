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

public import Papers.quantum_learning_and_measurement.ReceiverStabilitySingle

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A bound valid for every randomized sign report
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


variable {law : Rule} {q : Fit} {ps : List Sample} {gs : List (List Sample)} {ε : ℝ}
variable {f g : Direction → ℝ → ℝ} {s t : ℝ}

/-- `charge` is given by `(gs.map fun ps => B ps ^ 2).sum`. -/
def charge (B : List Sample → ℝ) (gs : List (List Sample)) :=
  (gs.map fun ps => B ps ^ 2).sum

theorem charge_nonneg (B : List Sample → ℝ) (gs : List (List Sample)) : 0 ≤ charge B gs := by
  induction gs with
  | nil => exact le_rfl
  | cons p gs ih => exact add_nonneg (sq_nonneg _) ih

theorem Survey.bound (h : Survey law q gs f s) (d : Direction) (B : List Sample → ℝ)
    (hb : ∀ ps ∈ gs, ∀ y, Program law q ps y → |transmission ps * y d| ≤ B ps) :
    Certified (charge B gs) (f d) s := by
  induction h with
  | done a => exact ⟨by dsimp; linarith,0,hasDerivAt_const _ _,by simp⟩
  | coin h0 h1 _ _ l r => exact (l hb).mix (r hb) (charge_nonneg _ _) h0 h1
  | @read p ps y _ _ _ _ _ hs _ _ l r =>
    have ht := fun u hu => hb u (List.mem_cons_of_mem p hu)
    apply ((l ht).sign (r ht) (charge_nonneg _ _)).weaken
    have hc := pow_le_pow_left₀ (abs_nonneg _) (hb p List.mem_cons_self y hs) 2
    rw [sq_abs] at hc
    have he : charge B (p::ps) = B p ^ 2 + charge B ps := rfl
    rw [he,add_comm]
    exact add_le_add_left hc _

theorem Survey.ceiling (d : Direction) (hd : d.signal = 1) (fit : Point)
    (B : List Sample → ℝ)
    (hb : ∀ ps ∈ gs, ∀ y, Program law q ps y → |transmission ps * y d| ≤ B ps) :
    Ceiling (Survey law q gs) fit (charge B gs) := by
  intro f s h hf
  obtain ⟨_,a,ha,hu⟩ := h.bound d B hb
  have he : a = 1 := by simpa [hd] using ha.unique (hf d)
  rw [he,one_pow,h.intercept d (residual fit)] at hu
  exact hu

theorem final_upper {δ : ℝ} (q : Fit) (h : permitted (allowance δ) ps)
    (hn : old ps = template) :
    Ceiling (Survey arbitrary q [ps]) singleTiming.fit (oneLimit δ ps ^ 2) := by
  have hc : charge (oneLimit δ) [ps] = oneLimit δ ps ^ 2 := by simp [charge]
  rw [← hc]
  apply Survey.ceiling (counter q) rfl
  intro us hu y hy
  rw [List.mem_singleton] at hu
  subst us
  exact estimate_changed h hn hy

theorem final_best {δ : ℝ} (q : Fit) (h : permitted (allowance δ) ps)
    (hn : old ps = template) :
    best (Survey arbitrary q [ps]) singleTiming.fit ≤ oneLimit δ ps ^ 2 :=
  (final_upper q h hn).best_le (sq_nonneg _)

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
