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

public import Papers.quantum_learning_and_measurement.ReceiverSharpWindow
public import Papers.quantum_learning_and_measurement.ReceiverInstrument

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Changing the background fit of an arbitrary protected block
-/

noncomputable section
namespace QuantumLearning.Receiver

open GuardedPhase

theorem normalizer_ge_one {n : ℕ} (b : Fin n → ℝ) :
    1 ≤ normalizer (fun _ => costRatio) b := by
  refine Finset.one_le_prod₀ (fun i _ => ?_)
  apply Real.one_le_sqrt.mpr
  exact le_add_of_nonneg_right (mul_nonneg costRatio_pos.le (sq_nonneg _))

theorem bound_shift {n : ℕ} (x : Fin n → ℕ) {d b : Fin n → ℝ}
    (hb : b ∈ cube (Fin n)) {e : ℝ} (he : 0 ≤ e)
    (hd : ∀ i, |d i| ≤ x i + e) :
    response (fun i => |d i|) (fun _ => costRatio) b ≤
      response (fun i => (x i:ℝ)) (fun _ => costRatio) b + n*e := by
  have hn := normalizer_ge_one b
  have hp := zero_lt_one.trans_le hn
  have hs : signal (fun i => |d i|) b ≤ signal (fun i => (x i:ℝ)) b + n*e := by
    have hc : (n:ℝ)*e = ∑ _i : Fin n, e := by simp
    rw [hc,signal,signal,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    apply le_trans (mul_le_mul_of_nonneg_right (hd i) (hb i).1)
    rw [add_mul]
    exact add_le_add_right (mul_le_of_le_one_right he (hb i).2) _
  rw [response,response]
  apply le_trans (div_le_div_of_nonneg_right hs hp.le)
  rw [add_div]
  exact add_le_add_right (div_le_self (by positivity) hn) _

theorem Instrument.block_shift {n m : ℕ} {fit : Point} {ds : List ℕ} {q r k : ℝ}
    (B : Instrument n m) {w : Fit} (h : Window fit.center r w)
    (hk : 0 < k) (hu : Covers fit (List.ofFn B.panel) ds) (hq : PriceBound ds q) :
    LawControl (inflate k q (n*shift r)) (B.law (probe w)) := by
  obtain ⟨x,rfl⟩ := of_length (hu.length.symm.trans (List.length_ofFn (f := B.panel)))
  obtain ⟨b,hb,hc⟩ := absolute_control fading_valid (B.rates (probe w)) B.physical
  rw [fading_ratio] at hc
  refine controls_law fading_valid B.physical B.positive B.complete hc ?_
  have hs : ∀ i, |B.rates (probe w) i| ≤ x i + shift r := by
    intro i
    have hx := hu.rate i (directions fit.center (B.panel i))
    have hv : panelSpeed fit.center (B.panel i) ≤ (x i:ℝ) := by
      rw [← along_rate]
      exact (le_abs_self _).trans hx
    exact (panel_sup (B.setting i) w (B.panel i)).trans
      ((sharp_panel_change (B.panel i) h).trans (add_le_add_left hv _))
  have h0 : 0 ≤ response (fun i => |B.rates (probe w) i|) (fun _ => costRatio) b :=
    div_nonneg (Finset.sum_nonneg (fun i _ =>
      mul_nonneg (abs_nonneg _) (hb i).1)) (zero_le_one.trans (normalizer_ge_one b))
  exact (square_shift hk h0 (bound_shift x hb (shift_nonneg h.nonneg) hs)).trans
    (price_increase hk (hq x rfl b hb))

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
