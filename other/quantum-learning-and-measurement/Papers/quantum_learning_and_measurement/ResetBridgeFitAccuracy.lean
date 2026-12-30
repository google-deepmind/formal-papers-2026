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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitCost

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}

variable {α β γ ι : Type} {R N M : ℕ}

variable {p j : ℕ} {u : ℝ}


theorem accurate_model (hv : traceless V) (hp : 0 < dim V) (hn : 0 < N) (hr : 0 < R)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hu : scale (dim V) N ξ ≤ 1 / 64) :
    let u := scale (dim V) N ξ
    let b := length R u
    0 < b ∧ b ≤ R ∧ (b = R ∨ 1 ≤ 128 * b * u) ∧
      ∃ P : Eval n (Model V), Lab V R N P ∧
        ∀ X, proc V X → P X (miss (fun W => proxySq V X W.val b ≤ 80*u)) ≤ 2*ξ := by
  let u := scale (dim V) N ξ
  have hu₀ := scale_pos hp hn hξ
  obtain ⟨hb,hb',hc,hbR⟩ := length_bounds hr hu₀ hu
  obtain ⟨j,hj,hj'⟩ := dyadic_scale hu₀ (by linarith)
  obtain ⟨he,he',hs⟩ := phase_scale hu₀ hb hc
  obtain ⟨P,hP,h⟩ := joint hv hp hb hb' he he' hξ hξ' j
  have hcost := total_affordable hn hξ hb hj hs.symm.le
  refine ⟨hb,hb',hbR,P,hP.cap ((Nat.floor_mono hcost).trans_eq (Nat.floor_natCast N)),
    fun X hx => ?_⟩
  exact hP.improve hx (fun W hw => scale_proxy hv hx W.prop hw hb hj' hs) (h X hx)

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
