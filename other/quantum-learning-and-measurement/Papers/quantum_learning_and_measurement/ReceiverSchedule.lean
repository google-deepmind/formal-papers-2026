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

public import Papers.quantum_learning_and_measurement.ReceiverMoments
public import Papers.quantum_learning_and_measurement.ReceiverChecked

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A bound for sign measurements with adaptive readout times and nuisance constraints
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- The same orientations must be used in all directions. -/
inductive Settings : List Panel → (Direction → ℝ) → Prop
  | nil : Settings [] (fun _ => 0)
  | cons {p : Panel} {ps : List Panel} {y : Direction → ℝ}
      (z : Orientation) (tail : Settings ps y) :
      Settings (p :: ps) (fun d => z.rate p d + y d)

theorem Settings.response {ps : List Panel} {y : Direction → ℝ} (h : Settings ps y)
    (d : Direction) : Response d ps (y d) := by
  induction h with
  | nil => exact .nil
  | cons z _ ih => exact .cons z ih

/-- A real-valued report of a finite randomized experiment. The first function
is the mean on each line through the locked point. The scalar is the second
moment there. At a measurement, the two future policies can be different. -/
inductive Report : List Panel → (Direction → ℝ → ℝ) → ℝ → Prop
  | done (ps : List Panel) (c : ℝ) : Report ps (fun _ _ => c) (c^2)
  | coin {ps : List Panel} {f g : Direction → ℝ → ℝ} {s t w : ℝ}
      (hw : 0 ≤ w) (hw' : w ≤ 1) (l : Report ps f s) (r : Report ps g t) :
      Report ps (fun d => mix w (f d) (g d)) (w*s+(1-w)*t)
  | read {pre tail : List Panel} {y : Direction → ℝ}
      {f g : Direction → ℝ → ℝ} {s t : ℝ}
      (ne : pre ≠ []) (set : Settings pre y)
      (l : Report tail f s) (r : Report tail g t) :
      Report (pre ++ tail)
        (fun d => signMean (visibility pre.length) (y d) (f d) (g d)) ((s+t)/2)

theorem Report.upper_bound {ps : List Panel} {f : Direction → ℝ → ℝ} {s : ℝ}
    (h : Report ps f s) {a : Node} {cs : List Cell} {fit : Point}
    (hd : cs.map Cell.data = ps) (hv : valid fit a cs = true) :
    Certified (((last a cs).cost : ℝ)-a.cost) (f (residual fit)) s := by
  induction h generalizing a cs with
  | done _ c =>
    exact ⟨by dsimp; linarith, 0, hasDerivAt_const _ _, by simp⟩
  | coin h0 h1 _ _ il ir =>
    apply (il hd hv).mix (ir hd hv) _ h0 h1
    exact sub_nonneg.mpr (by exact_mod_cast valid_mono hv)
  | @read pre tail y f g s t ne set _ _ il ir =>
    obtain ⟨u,v,rfl,hu,hw⟩ := split_panels hd
    have hn : u ≠ [] := fun he => ne (by simpa [he] using hu.symm)
    have htail := valid_tail hv
    have hq : (0:ℝ) ≤ (last (last a u) v).cost - ((last a u).cost : ℝ) :=
      sub_nonneg.mpr (by exact_mod_cast valid_mono htail)
    have hy := set.response (residual fit)
    rw [← hu] at hy
    have hb := valid_bound hn hv hy
    have he : pre.length = u.length := by rw [← hu, List.length_map]
    rw [last_append, he]
    apply ((il hw htail).sign (ir hw htail) hq).weaken
    linarith

/-- Unit response to the signal and zero first-order responses to all
constant backgrounds, with arbitrary specified signal slope. -/
def Selective (f : Direction → ℝ → ℝ) (k : ℝ) :=
  ∀ d : Direction, HasDerivAt (f d) (k*d.signal) 0

theorem template_upper {f : Direction → ℝ → ℝ} {s k : ℝ}
    (h : Report template f s) (hs : Selective f k) :
    k^2 ≤ (s-(f (residual location) 0)^2)*upper := by
  obtain ⟨_, df, hd, hb⟩ := h.upper_bound rfl every_interval
  have he : df = k := by simpa [residual] using hd.unique (hs (residual location))
  rw [he, endpoint] at hb
  simpa [origin] using hb

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
