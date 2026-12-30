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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitPhaseError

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


theorem phase_stage (hv : traceless V) (hp : 0 < dim V) (hm : 0 < m) (hr : m ≤ R)
    (he : 0 < η) (he' : η ≤ 1 / 8) (hy : proc V Y) (hk : 0 < k)
    (hc : 131072 * dim V ≤ (k : ℝ) * η ^ 2 * ξ) :
    ∃ p : Eval n (Model V), Lab V R (Fintype.card (Slots V)*((2*k)*depth m)) p ∧
      ∀ (j : ℕ), m ≤ 2*j → ∀ X, proc V X → (m ≠ 1 → Coherent V j (1/8) X Y) →
        p X (miss (fun W => Coherent V m η X W.val)) ≤ ξ := by
  obtain ⟨v,hv0,hv1⟩ := complex_design hv hp hm hy
  choose p hp' hg using fun i =>
    phase_trial (depth_pos m) ((depth_le hm).trans hr) (hv0 i).1
  obtain ⟨q,hq,hq'⟩ := collect (by positivity : 0 < 2*k) p hp'
  have ha (i) : Continuous (fun X => powered m v X i) :=
    (z_continuous _).pow _
  obtain ⟨p',hp'',hrisk⟩ := reliable (possible_compact hv m Y)
    ⟨Y,possible_nonempty m hy⟩ (fun _ h => h.1) ha hq
  refine ⟨p',hp'',fun j hj X hx hxy => ?_⟩
  have hf := feasible hx hm hj hxy
  apply hrisk X hf _ (η^2/32768) ξ (by positivity)
  · intro W hw hW
    exact extend hv hm hj hx hy W.prop hxy he.le he' (enough_phase hm he.le hf hw hv0 hv1 hW)
  refine (hq' X hx (powered m v X) 4 (by norm_num) (fun i => hg i X hx)).trans ?_
  rw [div_le_iff₀ (by positivity),Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hc]

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
