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

public import Papers.quantum_learning_and_measurement.ReceiverTiming

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Reading a lossless register once, at every step or at adaptive times
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- Lossless in reading a lossless register once, at every step or at adaptive times. -/
inductive Lossless (cap : ℕ) : List Panel → (Direction → ℝ → ℝ) → ℝ → Prop
  | done (ps : List Panel) (c : ℝ) : Lossless cap ps (fun _ _ => c) (c^2)
  | coin {ps : List Panel} {f g : Direction → ℝ → ℝ} {s t w : ℝ}
      (hw : 0 ≤ w) (hw' : w ≤ 1) (l : Lossless cap ps f s) (r : Lossless cap ps g t) :
      Lossless cap ps (fun d => mix w (f d) (g d)) (w*s+(1-w)*t)
  | read {pre tail : List Panel} {y : Direction → ℝ}
      {f g : Direction → ℝ → ℝ} {s t : ℝ}
      (ne : pre ≠ []) (small : pre.length ≤ cap) (sett : Settings pre y)
      (l : Lossless cap tail f s) (r : Lossless cap tail g t) :
      Lossless cap (pre ++ tail) (fun d => signMean 1 (y d) (f d) (g d)) ((s+t)/2)

/-- `rawPrice` is given by `if cap = 1 then squareSum ds else ds.sum^2`. -/
def rawPrice (cap : ℕ) (ds : List ℕ) := if cap = 1 then squareSum ds else ds.sum^2

theorem rawPrice_append {cap : ℕ} {xs ys : List ℕ} (h : xs.length ≤ cap) :
    rawPrice cap ys + xs.sum^2 ≤ rawPrice cap (xs ++ ys) := by
  by_cases he : cap = 1
  · simp only [rawPrice,he,ite_true,squareSum_append]
    have hh : xs.sum ^ 2 = squareSum xs := by
      cases xs with
      | nil => rfl
      | cons a xs =>
        have ht : xs = [] := by
          by_contra hn
          have hx := List.length_pos_iff.mpr hn
          simp only [List.length_cons] at h
          omega
        subst xs
        simp [squareSum]
    rw [hh,add_comm]
  · simp only [rawPrice,ite_eq_right he,List.sum_append]
    nlinarith only [Nat.zero_le (xs.sum*ys.sum)]

variable {cap : ℕ} {gs : List (List Panel)} {f : Direction → ℝ → ℝ} {s : ℝ}

theorem timed_lossless (h : Timed 1 gs f s)
    (hc : ∀ n ∈ gs.map List.length, n ≤ cap) : Lossless cap gs.flatten f s := by
  induction h with
  | done a => exact .done [] a
  | coin h0 h1 _ _ l r => exact .coin h0 h1 (l hc) (r hc)
  | read hn ho _ _ l r =>
    simp only [List.map_cons,List.forall_mem_cons] at hc
    rw [one_pow]
    exact .read hn hc.1 ho (l hc.2) (r hc.2)

theorem Lossless.upper {ps : List Panel} {fit : Point} {ds : List ℕ}
    (h : Lossless cap ps f s) (hr : Covers fit ps ds) :
    Certified (rawPrice cap ds) (f (residual fit)) s := by
  induction h generalizing ds with
  | done _ a => exact ⟨by dsimp; linarith,0,hasDerivAt_const _ _,by simp⟩
  | coin h0 h1 _ _ l r =>
    exact (l hr).mix (r hr) (Nat.cast_nonneg _) h0 h1
  | read _ small sett _ _ l r =>
    obtain ⟨x,y,rfl,hx,hy⟩ := hr.divide
    apply ((l hy).sign (r hy) (Nat.cast_nonneg _)).weaken
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (settings_cover sett hx) 2
    rw [sq_abs] at h1
    have hm := rawPrice_append (ys := y) (hx.length.symm.trans_le small)
    rw [one_mul]
    exact (add_le_add_right h1 _).trans (by exact_mod_cast hm)

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
