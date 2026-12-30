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

public import Papers.quantum_learning_and_measurement.ResetBridgeContinuation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Comparing the tree to a scalar bound on overlap

The same comparison applies with an isolated archive and with erasure.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

variable {L : ℕ} {m : Menu}


namespace Gram

variable {k : ℝ}

/-- `reduce` is given by `G.trim (G.c*k) (mul_nonneg G.hc hk.1) (mul_le_of_le_one_right G.hc
hk.2)`. -/
def reduce (G : Gram) (hk : k ∈ Set.Icc (0 : ℝ) 1) : Gram :=
  G.trim (G.c*k) (mul_nonneg G.hc hk.1) (mul_le_of_le_one_right G.hc hk.2)

lemma reduce_score (G : Gram) (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    (G.reduce hk).score 1 = G.score k := by
  change Real.sqrt (G.mass^2-(2*1*(G.c*k))^2) = _
  rw [score]
  ring_nf

end Gram

namespace Plan

lemma sum_weight (p : m.Path) : ∑ i, (p.stop i).weight = 1 := by
  rw [show (∑ i, (p.stop i).weight) = (∑ i, (p.stop i).mass)/2 from
    (Finset.sum_div ..).symm]
  simp only [Gram.mass,Finset.sum_add_distrib,p.probabilities.1,p.probabilities.2]
  norm_num

lemma sum_c (p : m.Path) : ∑ i, (p.stop i).c ≤ 1 :=
  (Finset.sum_le_sum fun i _ => (p.stop i).c_le).trans_eq p.sum_weight

theorem weighted_score (p : m.Path) (G : Gram) {k : ℝ} {K : Fin m.L → ℝ}
    (hk : k ∈ Set.Icc (0 : ℝ) 1) (hK : ∀ i, K i ∈ Set.Icc (0 : ℝ) 1)
    (h : k ≤ ∑ i, (p.stop i).c * K i) :
    ∑ i, (G.schur (p.stop i)).score (K i) ≤ G.score k := by
  let R := fun i => (G.schur (p.stop i)).reduce (hK i)
  have he : (G.reduce hk).Relaxed R := by
    constructor
    · change G.a = ∑ i, G.a*(p.stop i).a
      rw [← Finset.mul_sum,p.probabilities.1,mul_one]
    · change G.b = ∑ i, G.b*(p.stop i).b
      rw [← Finset.mul_sum,p.probabilities.2,mul_one]
    · change G.c*k ≤ ∑ i, G.c*(p.stop i).c*K i
      simp only [mul_assoc,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left h G.hc
  simpa only [R,Gram.reduce_score] using he.contrast zero_le_one le_rfl

end Plan

namespace Tree

/-- `kernel` is given by `capped (Real.sqrt t.info)`. -/
def kernel (t : Tree) := capped (Real.sqrt t.info)

theorem kernel_range (t : Tree) : t.kernel ∈ Set.Icc (0:ℝ) 1 :=
  ⟨capped_nonneg (Real.sqrt_nonneg _),Real.cos_le_one _⟩

theorem bound_node {next : Fin m.L → Tree} {k : ℝ} {K : Fin m.L → ℝ} {a d : Bool}
    (hk : k ∈ Set.Icc (0 : ℝ) 1) (hK : ∀ i, K i ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ p : m.Path, k ≤ ∑ i, (p.stop i).c * K i)
    (h₁ : ∀ i, m.allowed i → ∀ G, (next i).value a d G ≤ G.score (K i)) (G : Gram) :
    (node m next).value a d G ≤ G.score k := by
  obtain ⟨P,p,hP,_,he⟩ := recursion m next a d G
  rw [he]
  refine le_trans ?_ (hP.relaxed.contrast hk.1 hk.2)
  apply Finset.sum_le_sum
  intro i _
  refine le_trans ?_ (((p i).weighted_score ((P i).keep a) hk hK (h _)).trans
    (((P i).to_keep a).score _))
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : m.allowed j
  · exact h₁ j hj _
  rw [(p i).forbidden j hj,Gram.schur_zero,at_zero,Gram.score_zero]

theorem kernel_bound (next : Fin m.L → Tree) (p : m.Path) :
    (node m next).kernel ≤ ∑ i, (p.stop i).c * (next i).kernel := by
  let F := (node m next).info
  let r := ∑ i, (p.stop i).c * (next i).kernel
  have hr : 0 ≤ r :=
    Finset.sum_nonneg fun i _ => mul_nonneg (p.stop i).hc (next i).kernel_range.1
  have hr' : r ≤ 1 := (Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_right (p.stop i).hc (next i).kernel_range.2).trans p.sum_c
  change capped (Real.sqrt F) ≤ r
  by_cases h : Real.pi/2 ≤ Real.sqrt F
  · rw [(capped_zero (Real.sqrt_nonneg _)).mpr h]
    exact hr
  let w := fun i => min (Real.pi/2) (Real.sqrt (next i).info)
  obtain ⟨s⟩ := Plan.series p
  have h₁ (t) : (∑ i, Plane.sq ((s.y i).v t)) +
      (∑ i, Plane.sq ((s.y i).x t) * (w i)^2) ≤ (Real.sqrt F)^2 := by
    rw [Real.sq_sqrt (node m next).info_nonneg]
    refine le_trans (add_le_add (s.speed t) ?_) ((info_max m next).2 _ (s.permitted t))
    apply Finset.sum_le_sum
    intro i _
    refine mul_le_mul_of_nonneg_left ?_ (Plane.sq_nonnegative _)
    have hw : 0 ≤ w i := le_min (by linarith [Real.pi_pos]) (Real.sqrt_nonneg _)
    exact (pow_le_pow_left₀ hw (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (next i).info_nonneg)
  have h₂ := Plane.lifted_arc s.y w (fun t => (s.permitted t).2.1)
    (Real.sqrt_nonneg _) h₁
  have he (i) : Plane.dot ((s.y i).x 0) ((s.y i).x 1) = (p.stop i).c := by
    rw [(s.reached i).1,(s.reached i).2,Gram.base_dot]
  simp only [he] at h₂
  rw [capped,min_eq_right (le_of_not_ge h)]
  exact (Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg r)
    (by linarith [Real.pi_pos]) h₂).trans_eq (Real.cos_arccos (by linarith) hr')

theorem upper_kernel (t : Tree) (a d : Bool) (G : Gram) :
    t.value a d G ≤ G.score t.kernel := by
  induction t generalizing G with
  | done =>
    simp [terminal,kernel,info,capped,min_eq_right (show 0 ≤ Real.pi/2 by linarith [Real.pi_pos])]
  | node m next ih =>
    exact bound_node (node m next).kernel_range (fun j => (next j).kernel_range)
      (kernel_bound next) (fun j _ => ih j) G

theorem sine_upper (t : Tree) (a d : Bool) :
    t.value a d prior ≤ Real.sin (min (Real.pi/2) (Real.sqrt t.info)) := by
  refine (t.upper_kernel a d prior).trans_eq ?_
  let w := min (Real.pi/2) (Real.sqrt t.info)
  have h : 0 ≤ w := le_min (by linarith [Real.pi_pos]) (Real.sqrt_nonneg _)
  have h' : w ≤ Real.pi := (min_le_left _ _).trans (by linarith [Real.pi_pos])
  have he : prior.score t.kernel = Real.sqrt (1-(Real.cos w)^2) := by
    change Real.sqrt (((1/2)*1+(1/2)*1)^2 - (2*Real.cos w*((1/2)*1))^2) = _
    ring_nf
  rw [he,← Real.sin_sq,Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi h h')]

end Tree
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
