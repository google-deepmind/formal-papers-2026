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

public import Papers.quantum_learning_and_measurement.ReceiverEarly

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# All finite measurements after the last protected call
-/

noncomputable section
namespace QuantumLearning.Receiver

open GuardedPhase

variable {n m limit : ℕ} {ps : List Panel} {f : Direction → ℝ → ℝ} {s : ℝ}

theorem Protocol.nominal (h : Protocol limit ps f s) (d e : Direction) :
    f d 0 = f e 0 := by
  induction h with
  | done => rfl
  | coin _ _ _ _ il ir => simp only [mix,il,ir]
  | measure _ _ _ _ ih => simp only [Instrument.zero,ih]

theorem Protocol.limit_of_length (h : Protocol limit ps f s) (hl : ps.length ≤ n) :
    Protocol n ps f s := by
  induction h with
  | done => exact .done _ _
  | coin ha hb _ _ il ir => exact .coin ha hb (il hl) (ir hl)
  | measure B hn _ _ ih =>
    rw [List.length_append,List.length_ofFn] at hl
    exact .measure B hn (by omega) (fun y => ih y (by omega))

theorem Protocol.empty_control (h : Protocol limit ps f s) (he : ps = []) (d : Direction) :
    Certified 0 (f d) s := by
  induction h with
  | done => exact ⟨by dsimp; linarith,0,hasDerivAt_const _ _,by simp⟩
  | coin ha hb _ _ il ir => exact (il he).mix (ir he) le_rfl ha hb
  | measure B hn _ _ _ =>
    have hl := congrArg List.length he
    rw [List.length_append,List.length_ofFn,List.length_nil] at hl
    omega

theorem Instrument.full_control (B : Instrument 200 m) (w : Fit)
    (hp : List.ofFn B.panel = template) : LawControl (fullPrice w) (B.law (probe w)) := by
  have he : B.panel = exposures := List.ofFn_injective (hp.trans exposures_eq.symm)
  obtain ⟨b,hb,hc⟩ := absolute_control fading_valid (B.rates (probe w)) B.physical
  refine controls_law fading_valid B.physical B.positive B.complete hc ?_
  have hs : ∀ i, |(|B.rates (probe w) i|)| ≤ demand w i := by
    intro i
    rw [abs_abs,Instrument.rates,he]
    exact panel_sup _ _ _
  have hv := pow_le_pow_left₀ (abs_nonneg _) (bound_signals (x := fun i => |B.rates (probe w) i|) w
      hb hs) 2
  rw [sq_abs] at hv
  exact hv

theorem measure_final (B : Instrument n m) (w : Fit)
    {g : Fin m → Direction → ℝ → ℝ} {t : Fin m → ℝ}
    (ht : ∀ y, Protocol limit ps (g y) (t y))
    (he : List.ofFn B.panel ++ ps = template) (hn : 200 ≤ n) :
    Certified (fullPrice w) (fun a => ∑ y, B.law (probe w) y a * g y (probe w) a)
      (∑ y, B.nominal y * t y) := by
  have hl := congrArg List.length he
  rw [List.length_append,List.length_ofFn,template_size] at hl
  have hs : ps = [] := List.length_eq_zero_iff.mp (by omega)
  have hk : n = 200 := by omega
  subst n
  rw [hs,List.append_nil] at he
  have hc := (B.full_control w he).follow (f := fun y => g y (probe w)) (s := t) le_rfl
    (fun y => (ht y).empty_control hs _)
  simpa only [Instrument.zero,add_zero] using hc

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
