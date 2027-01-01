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

public import Papers.quantum_learning_and_measurement.ResetBridgeCharge

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Combining branches with equal ending laws

The classical balanced posterior measurement preserves every
future product-state contrast simultaneously.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gram

theorem product_score (G : Gram) {P : Gram} {q k : ℝ} (hq : 0 ≤ q)
    (hk : k ∈ Set.Icc (0 : ℝ) 1) (he : P.a = q ∧ P.b = q ∧ P.c ≤ q * k) (z : ℝ) :
    q*G.score (k*z) ≤ (G.schur P).score z := by
  have hh : (G.schur P).Covers ((G.reduce hk).scale q hq) := by
    refine ⟨(congrArg (G.a * ·) he.1).trans (mul_comm ..),
      (congrArg (G.b * ·) he.2.1).trans (mul_comm ..),?_⟩
    change G.c*P.c ≤ q*(G.c*k)
    exact (mul_le_mul_of_nonneg_left he.2.2 G.hc).trans_eq (by ring)
  have he' : (G.reduce hk).score z = G.score (k*z) := by
    change Real.sqrt (G.mass^2-(2*z*(G.c*k))^2) = _
    rw [score]
    ring_nf
  rw [← he',← G.reduce hk |>.score_scale z hq]
  exact hh.score z

end Gram

namespace Tree

/-- `Yields` is given by `∀ G, ∑ i, w i * G.score (z i) ≤ t.value false false G`. -/
def Yields {Ω : Type} [Fintype Ω] (t : Tree) (w z : Ω → ℝ) : Prop :=
  ∀ G, ∑ i, w i * G.score (z i) ≤ t.value false false G

variable {m : Menu} {next : Fin m.L → Tree}
variable {Ω : Fin m.L → Type} [∀ i, Fintype (Ω i)]
variable {q k : Fin m.L → ℝ} {w z : ∀ i, Ω i → ℝ}

theorem balanced_branch (hq : m.Law q) (hk : ∀ i, k i ∈ Set.Icc (0 : ℝ) 1)
    {p : m.Path} (hp : ∀ i, (p.stop i).a = q i ∧ (p.stop i).b = q i ∧
      (p.stop i).c ≤ q i * k i)
    (hw : ∀ i j, 0 ≤ w i j) (h : ∀ i, m.allowed i → (next i).Yields (w i) (z i))
    (G : Gram) (hr : G.c ^ 2 = G.a * G.b) :
    (∑ i, ∑ j, q i * w i j * G.score (k i*z i j)) ≤ after next false false G p := by
  unfold after
  rw [Gram.keep_rank_one _ hr]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : m.allowed i
  · refine le_trans ?_ (h i hi _)
    apply Finset.sum_le_sum
    intro j _
    rw [mul_comm (q i),mul_assoc]
    exact mul_le_mul_of_nonneg_left (G.product_score (hq.1 i) (hk i) (hp i) _) (hw _ _)
  · simp only [hq.2.2 i hi,zero_mul,Finset.sum_const_zero]
    exact (next _).nonnegative _ _ _

theorem combine (hq : m.Law q) (hk : ∀ i, k i ∈ Set.Icc (0 : ℝ) 1) (hp : m.Supports q k)
    (hw : ∀ i j, 0 ≤ w i j) (h : ∀ i, m.allowed i → (next i).Yields (w i) (z i)) :
    (node m next).Yields (fun y : Σ i, Ω i => q y.1 * w y.1 y.2)
      (fun y => k y.1 * z y.1 y.2) := by
  intro G
  obtain ⟨p,he⟩ := hp
  obtain ⟨P,Q,hG,hP,hQ,_,hs⟩ := G.balanced
  have ha := balanced_branch hq hk he hw h P hP
  have hb := balanced_branch hq hk he hw h Q hQ
  have ht := finite_labels (next := next) (p := fun _ => p) (a := false) (d := false)
    hG.bool (fun _ hh => (Bool.false_ne_true hh).elim)
  simp only [Fintype.sum_bool,Bool.false_eq_true,↓reduceIte] at ht
  rw [Fintype.sum_sigma]
  refine le_trans ?_ ((add_le_add ha hb).trans ((add_comm _ _).trans_le ht))
  simp only [← Finset.sum_add_distrib,← mul_add,hs]
  exact le_rfl

end Tree
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
