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

public import Papers.quantum_learning_and_measurement.ResetBridgePosteriors

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Achievable scores of a two-ending experiment

The fresh split is constructed from its prior-weighted version. Bounds on
square roots are always checked by one-sided inequalities on squares.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P : Gram} {γ : Angle} {t : Tree}


namespace Check


/-- `Achieves` is given by `∀ G : Gram, G.bias = 0 → G.link ≤ G.mass*x → G.mass*v ≤ t.value true
false G`. -/
def Achieves (t : Tree) (x v : ℝ) : Prop :=
  ∀ G : Gram, G.bias = 0 → G.link ≤ G.mass*x → G.mass*v ≤ t.value true false G

theorem finish_call {n : ℕ} {p d x w v : ℝ} (hn : n ≤ 86) (h : G.Represents p d x)
    (hw : d ^ 2 + x ^ 2 + w ^ 2 ≤ p ^ 2) (hv : 0 ≤ v)
    (he : x * Real.cos (n * pulse.θ) - w * Real.sin (n * pulse.θ) ≤ v) :
    (G.calls pulse n).link ≤ v := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg (Nat.cast_nonneg n) pulse.nonneg) ((pulse_short hn).le.trans
      (show Real.pi/2 ≤ Real.pi by linarith [Real.pi_pos]))
  have hg : w ≤ G.gap := by
    rw [Gram.gap,h.1,h.2.1,h.2.2]
    exact Real.le_sqrt_of_sq_le (by linarith only [hw])
  rw [Gram.calls_link _ _ _ (pulse_short hn).le,h.2.2]
  exact max_le hv ((sub_le_sub_left (mul_le_mul_of_nonneg_right hg hs) _).trans he)

theorem weighted_lower {A B : Tree} {w : Window} {S T : Gram}
    (hr : G.ClassicalPrior) (hx : 0 < G.link) (hs : (G.schur w.opening).Split S T) :
    A.value true false S + B.value true false (T.calls w.γ w.B) ≤
      (w.tree A B).value true false G := by
  obtain ⟨P,R,hp,he,hf⟩ := Gram.split_undo hr hx hs
  have hl := w.lower A B true G hp
  change A.value true false (G.schur P) + B.value true false (G.schur (R.calls w.γ w.B)) ≤ _ at hl
  rwa [he,← Gram.calls_schur hr,hf] at hl

lemma score_floor {x v k : ℝ} (hk : 0 ≤ k) (hx : G.link ≤ x)
    (hv : v ^ 2 + (k * x) ^ 2 ≤ G.mass ^ 2) : v ≤ G.score k := by
  rw [Gram.score_link]
  apply Real.le_sqrt_of_sq_le
  linarith only [hv,pow_le_pow_left₀ (mul_nonneg hk G.link_nonneg)
    (mul_le_mul_of_nonneg_left hx hk) 2]

theorem Row.attain (r : Row) (hγ : r.w.γ = pulse) (hn : r.w.B ≤ 86)
    {x d q y z w v a b : ℝ} (hx : 0 < x) (hd : d ^ 2 + x ^ 2 = 1)
    (hq : 0 ≤ q) (hp : 0 ≤ 1 - q) (hy : 0 ≤ y) (hz : z ^ 2 + y ^ 2 = 1)
    (hh : 0 ≤ pulse.ks r.w.J * x - q * y)
    (hw : (d - q * z) ^ 2 + (pulse.ks r.w.J * x - q * y) ^ 2 + w ^ 2 ≤ (1 - q) ^ 2) (hv : 0 ≤ v)
    (he : (pulse.ks r.w.J * x - q * y) * Real.cos (r.w.B * pulse.θ) - w * Real.sin (r.w.B *
        pulse.θ) ≤ v)
    (ha : a ^ 2 + (Tree.product pulse r.l * (q * y)) ^ 2 ≤ q ^ 2)
    (hb : b ^ 2 + (Tree.product pulse r.r * v) ^ 2 ≤ (1 - q) ^ 2) :
    Achieves r.tree x (a+b) := by
  obtain ⟨P,hP⟩ := Gram.make (show (0:ℝ) ≤ 1 from zero_le_one) hx.le
    (hd.trans_le (one_pow 2).symm.le)
  obtain ⟨S,hS⟩ := Gram.make hq (mul_nonneg hq hy)
    (show (q*z)^2+(q*y)^2 ≤ q^2 by rw [mul_pow,mul_pow,← mul_add,hz,mul_one])
  obtain ⟨T,hT⟩ := Gram.make hp hh (show (d-q*z)^2+(pulse.ks r.w.J*x-q*y)^2 ≤ (1-q)^2 by
    linarith only [hw,sq_nonneg w])
  have hr := hP.pure (hd.trans (one_pow _).symm)
  have hc : (P.schur r.w.opening).Split S T := by
    rw [Window.opening,hγ,Gram.split_iff]
    have h := hP.fresh pulse r.w.J
    rw [h.1,h.2.1,h.2.2,hS.1,hS.2.1,hS.2.2,hT.1,hT.2.1,hT.2.2]
    exact ⟨by ring,by ring,by ring⟩
  have hl := weighted_lower (A := r.left) (B := r.right)
    hr (hP.2.2.symm ▸ hx) hc
  rw [left,right,hγ,Tree.chain_score,Tree.chain_score] at hl
  have h₁ : a ≤ S.score (Tree.product pulse r.l) :=
    score_floor (Tree.product_range _ _).1 hS.2.2.le (by rw [hS.1]; exact ha)
  have h₂ : b ≤ (T.calls pulse r.w.B).score (Tree.product pulse r.r) :=
    score_floor (Tree.product_range _ _).1 (finish_call hn hT hw hv he)
      (by rw [Gram.calls_mass,hT.1]; exact hb)
  intro G hG hxG
  exact (mul_le_mul_of_nonneg_left ((add_le_add h₁ h₂).trans hl) G.mass_nonneg).trans
    (Tree.measure_signs hP rfl hG hxG)

end Check
end Gap
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
