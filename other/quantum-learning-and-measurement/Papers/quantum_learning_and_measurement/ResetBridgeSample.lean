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

public import Papers.quantum_learning_and_measurement.ResetBridgeDual

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Applying the dual comparison to the actual call-by-call menu
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gram
variable {G : Gram} {p d x : ℝ}

lemma Represents.fresh (h : G.Represents p d x) (γ : Angle) (n : ℕ) :
    (G.schur (Gram.fresh.calls γ n)).Represents p d (γ.ks n*x) := by
  refine ⟨?_,?_,?_⟩
  · simp only [mass,schur,calls_left,calls_right,Gram.fresh,mul_one]
    exact h.1
  · simp only [bias,schur,calls_left,calls_right,Gram.fresh,mul_one]
    exact h.2.1
  · rw [← h.2.2]
    simp only [link,schur,calls_fresh,Angle.ks]
    ring

end Gram

namespace Gap.Face

variable {x d p v : ℝ} {γ : Angle} {A B : Tree} {f g h : Face} {w : Window}

theorem sample_window (hp : d ^ 2 + x ^ 2 = 1)
    (h : ∀ G S T : Gram, G.Represents 1 d x → (G.schur w.opening).Split S T →
      A.value false false S + B.value false false (T.calls w.γ w.B) ≤ v) :
    sample (w.tree A B) x d v := by
  intro G hG
  have hr := hG.pure (hp.trans (one_pow _).symm)
  obtain ⟨p,he⟩ := Tree.ray_max (m := w.menu) (w.next A B) false hr hG.1
  obtain ⟨hs,ht⟩ := w.path_split p
  rw [Window.tree,he,w.after_eq A B false G p,Gram.keep_rank_one _ hr,ht,
    ← Gram.calls_schur hr]
  exact h G _ _ hG (hs.schur G)

theorem Dual.sample (hf : f.Bound A) (hg : g.Bound B)
    (hh : Dual (Real.cos (w.B * w.γ.θ)) (Real.sin (w.B * w.γ.θ)) f g h)
    (hn : w.B * w.γ.θ ≤ Real.pi / 2) (hp : d ^ 2 + x ^ 2 = 1)
    (he : h.amount 1 d (w.γ.ks w.J * x) ≤ v) :
    Face.sample (w.tree A B) x d v := by
  apply sample_window hp
  intro G S T hG hs
  refine (add_le_add (hf S) (hg _)).trans ((hh.split hn hs).trans ?_)
  rw [show w.opening = Gram.fresh.calls w.γ w.J from rfl,
    h.fee_eq (hG.fresh w.γ w.J)]
  exact he

theorem Dual.margin {a b u : ℝ} {k : Face}
    (hf : f.Bound A) (hg : g.Bound B)
    (hh : Dual (Real.cos (w.B * w.γ.θ)) (Real.sin (w.B * w.γ.θ)) f g h)
    (hn : w.B * w.γ.θ ≤ Real.pi / 2)
    (he : h.amount 1 (D u) (w.γ.ks w.J * X u) ≤ k.amount 1 (D u) (X u) - k.B * slack a b) :
    k.Margin (w.tree A B) a b u :=
  hh.sample hf hg hn (circle _) he

end Gap.Face
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
