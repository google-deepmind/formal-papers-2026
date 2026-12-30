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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewRepeat

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge
open Precision Dyadic

variable {A Ω : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Mat A}
  {D : E →L[ℝ] Mat A} {v : E}
variable {depth : Ω → ℕ} {H : ∀ z, Mat (Fin (depth z) → A)}

variable {X : Mat A}

/-- `short` is given by `min (depth z) k`. -/
def short (depth : Ω → ℕ) (k : ℕ) (z : Ω) := min (depth z) k

omit [Fintype Ω] in
lemma shorten (hv : traceless V) (hx : proc V X)
    (hh : ∀ z, (H z).PosSemidef) (k : ℕ) (z : Ω) :
    ∃ G : Mat (Fin (short depth k z) → A), G.PosSemidef ∧
      ∀ Y : ℕ → Mat A, (∀ i, proc V (Y i)) →
        rp G (tape (short depth k z) Y) =
          prob H z (feed X 0 (fun i : Fin k => Y i)) := by
  have he (Y : ℕ → Mat A) (j : ℕ) (hj : j < k) :
      feed X 0 (fun i : Fin k => Y i) j = Y j := by
    simpa only [zero_add] using feed_inside X 0 (fun i : Fin k => Y i) ⟨j,hj⟩
  unfold short
  rcases le_total (depth z) k with hk|hk
  · rw [min_eq_left hk]
    refine ⟨H z,hh z,fun Y _ => ?_⟩
    have hy : (fun i : Fin (depth z) => feed X 0 (fun a : Fin k => Y a) i) =
        (fun i : Fin (depth z) => Y i) := funext fun i => he Y i (i.isLt.trans_le hk)
    rw [prob,tape,tape,hy]
  rw [min_eq_right hk]
  obtain ⟨G,hg,hc⟩ := cutoff hv hx (hh z) k
  refine ⟨G,hg,fun Y hy => ?_⟩
  have hq := hc _ (feed_valid hx 0 (fun i : Fin k => hy i))
    (fun i hi => feed_after X _ _ (by omega))
  have ha : (fun i : Fin k => feed X 0 (fun a : Fin k => Y a) i) =
      (fun i : Fin k => Y i) := funext fun i => he Y i i.isLt
  rw [tape,ha] at hq
  exact congrArg Complex.re hq

theorem short_readout (h : Readout V depth H) (s : Surface V f D) (k : ℕ) (v : E) :
    ∃ G : ∀ z, Mat (Fin (short depth k z) → A), Readout V (short depth k) G ∧
      base G (f 0) = base H (f 0) ∧ observe v (record G f) = variation H f v 0 k := by
  choose G hg he using shorten s.proper (s.valid 0) h.positive k
  refine ⟨G,⟨hg,fun Y hy => ?_⟩,?_,?_⟩
  · exact (sum_congr rfl (fun z _ => he z Y hy)).trans
      (h.normalized _ (feed_valid (s.valid 0) 0 (fun i => hy i)))
  · funext z
    have hz := he z (fun _ => f 0) (fun _ => s.valid 0)
    rw [feed_equal] at hz
    exact hz
  · funext z t
    exact he z (fun _ => line v f t) (fun _ => s.valid _)

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
