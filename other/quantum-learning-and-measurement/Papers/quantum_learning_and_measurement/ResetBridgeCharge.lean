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

public import Papers.quantum_learning_and_measurement.ResetBridgeCutoff

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Truncating the stopping block with a uniform charge bound
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

namespace Menu
variable {m : Menu} {q k : Fin m.L → ℝ}


variable {x B : ℝ} {t : Fin m.L}

lemma later_mean (q : Fin m.L → ℝ) (t : Fin m.L) (z : ℝ) :
    ∑ i, q i * later t 0 z i = tailMass q t.castSucc * z := by
  have he : (past t.castSucc)ᶜ = Finset.univ.filter (fun i => t ≤ i) := by
    ext i
    simp [mem_past]
  rw [tailMass,he,Finset.sum_mul,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_or_ge i t with h|h
  · rw [later,ite_eq_left h,mul_zero,ite_eq_right h.not_ge]
  · rw [later,ite_eq_right h.not_gt,ite_eq_left h]

lemma charge {p S : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ B) (hu : B ≤ 1 / 2) (hs : 0 ≤ S)
    (he : S ≤ 2 * B * Real.sqrt p) :
    ∃ z, 0 ≤ z ∧ z ≤ 4*B^2 ∧ z ≤ 1 ∧ p*z = S^2 := by
  have h : S^2 ≤ p*(4*B^2) :=
    (pow_le_pow_left₀ hs he 2).trans_eq (by rw [mul_pow,Real.sq_sqrt hp];ring)
  have hc : 4*B^2 ≤ 1 := by nlinarith
  rcases hp.eq_or_lt with hz|hz
  · exact ⟨0,le_rfl,by positivity,zero_le_one,by rw [mul_zero];nlinarith [sq_nonneg S]⟩
  have h' : S^2/p ≤ 4*B^2 := (div_le_iff₀ hz).mpr (h.trans_eq (mul_comm _ _))
  exact ⟨_,div_nonneg (sq_nonneg _) hp,h',h'.trans hc,mul_div_cancel₀ _ hz.ne'⟩

/-- Fields of `Priced` for truncating the stopping block with a uniform charge bound: `supports`,
`factors`, `range`, `deficit`. -/
structure Priced (m : Menu) (q k z : Fin m.L → ℝ) (B : ℝ) : Prop where
  /-- `Priced.supports` has type `m.Supports q k`. -/
  supports : m.Supports q k
  /-- `Priced.factors` has type `∀ i, k i ∈ Set.Icc (0:ℝ) 1`. -/
  factors : ∀ i, k i ∈ Set.Icc (0:ℝ) 1
  /-- `Priced.range` has type `∀ i, z i ∈ Set.Icc (0:ℝ) (4*B^2)`. -/
  range : ∀ i, z i ∈ Set.Icc (0:ℝ) (4*B^2)
  /-- `Priced.deficit` has type `∀ i, (k i)^2 ≤ 1 - (3/32)*z i`. -/
  deficit : ∀ i, (k i)^2 ≤ 1 - (3/32)*z i

theorem Law.read_at (h : m.Law q) {j : Fin m.L} (hj : Final m.allowed j)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hb : 0 < B) (hu : B ≤ 1 / 2)
    (hw : x * width m.γ j.succ ≤ B) :
    ∃ k z, m.Priced q k z B ∧ ∑ i, q i*z i = (x*m.signal q)^2 := by
  obtain ⟨t,ht,he,he'⟩ := h.cutoff hj hx hb hw
  have hs := mul_nonneg hx (m.signal_nonneg q)
  obtain ⟨z,hz,hz',hz₁,hz₂⟩ := charge (h.tail _) hb.le hu hs he
  let K := 1-z/16
  let u := fun i => (1/4)*(x*m.earned q i)^2
  have hk : K ∈ Set.Icc (0:ℝ) 1 := by unfold K;exact ⟨by linarith,by linarith⟩
  have hsmall {i : Fin (m.L+1)} (hi : i ≤ t.castSucc) (v : Fin (m.L+1)) :
      x*m.earned q v ≤ Real.sqrt (tailMass q i) := by
    have ha := mul_le_mul_of_nonneg_left (m.earned_range q v).2 hx
    have hb' := mul_le_of_le_one_left (Real.sqrt_nonneg (tailMass q t.castSucc))
      (show 2*B ≤ 1 by linarith)
    exact ha.trans (he.trans (hb'.trans (Real.sqrt_le_sqrt (tail_antitone h.1 hi))))
  refine ⟨later t 1 K,later t 0 z,⟨h.threshold (t := t) (u := u) ?_ ?_ ?_ hk ?_,
    ?_,?_,?_⟩,(later_mean _ _ _).trans hz₂⟩
  · simp [u,earned_zero]
  · intro i hi
    exact ⟨by unfold u;positivity,sub_nonneg.mp (Gram.cost_nonneg (h.tail _)
      (mul_nonneg hx (m.earned_range _ i).1) (hsmall hi _))⟩
  · intro i hi hl hr
    have hθ := mul_nonneg hx (m.γ i).nonneg
    have hθ' := (mul_le_mul_of_nonneg_left (angle_le (hi.trans ht)) hx).trans (hw.trans hu)
    have hs' := hsmall (Fin.castSucc_le_castSucc_iff.mpr hi) i.succ
    unfold u at *
    rw [earned_next,mul_add,← mul_assoc x] at hs' ⊢
    exact Gram.weak_gain (h.tail _) (mul_nonneg hx (m.earned_range _ _).1) hθ hθ'
      (mul_le_of_le_one_left (m.γ i).nonneg hx') hs' hl hr
  · unfold u K
    linarith only [hz₂,pow_le_pow_left₀ (div_nonneg hs (by norm_num : (0:ℝ) ≤ 2)) he' 2]
  · intro i
    unfold later
    split
    · exact ⟨zero_le_one,le_rfl⟩
    · exact hk
  · intro i
    unfold later
    split
    · exact ⟨le_rfl,by positivity⟩
    · exact ⟨hz,hz'⟩
  · intro i
    unfold later K
    split
    · norm_num
    · nlinarith

end Menu
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
