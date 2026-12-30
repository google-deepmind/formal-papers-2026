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

public import Papers.quantum_learning_and_measurement.GatePairParts

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Eliminating one instruction without decreasing its total return

The three coordinates of the unnormalized matrix are the constraints.
A signed linear dependence is oriented to increase the objective.
The trace bound also handles instructions of zero mass.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

namespace Gram

variable {r : Type} [Fintype r] {P : r → Gram} {g : r → ℝ}

/-- Fields of `Dependence` for eliminating one instruction without decreasing its total return:
`left`, `right`, `cross`. -/
structure Dependence (P : r → Gram) (g : r → ℝ) : Prop where
  /-- `Dependence.left` has type `∑ i, g i * (P i).a = 0`. -/
  left : ∑ i, g i * (P i).a = 0
  /-- `Dependence.right` has type `∑ i, g i * (P i).b = 0`. -/
  right : ∑ i, g i * (P i).b = 0
  /-- `Dependence.cross` has type `∑ i, g i * (P i).c = 0`. -/
  cross : ∑ i, g i * (P i).c = 0

theorem Dependence.neg (h : Dependence P g) : Dependence P (-g) := by
  constructor <;> simp [neg_mul,Finset.sum_neg_distrib,h.left,h.right,h.cross]

theorem many (P : r → Gram) (h : 3 < Fintype.card r) :
    ∃ g, Dependence P g ∧ ∃ i, 0 < g i := by
  let v := fun i => ![(P i).a,(P i).b,(P i).c]
  have hi : ¬ LinearIndependent ℝ v := by
    intro he
    have h' := he.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_fin] at h'
    exact h.not_ge h'
  obtain ⟨g,hg,i,he⟩ := Fintype.not_linearIndependent_iff.mp hi
  have hz (j) : ∑ i, g i * v i j = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hg j
  have hd : Dependence P g := ⟨hz 0,hz 1,hz 2⟩
  rcases lt_or_gt_of_ne he with hi|hi
  · exact ⟨_,hd.neg,i,neg_pos.mpr hi⟩
  · exact ⟨_,hd,i,hi⟩

theorem orient (P : r → Gram) (v : r → ℝ) (h : 3 < Fintype.card r)
    (hv : ∀ i, v i ≤ (P i).mass) :
    ∃ g, Dependence P g ∧ (∑ i, g i * v i) ≤ 0 ∧ ∃ i, 0 < g i := by
  obtain ⟨g,hg,i,hi⟩ := many P h
  rcases le_or_gt (∑ i, g i * v i) 0 with s|s
  · exact ⟨_,hg,s,i,hi⟩
  have hn : ∃ k, g k < 0 := by
    by_contra! hh
    have hle := Finset.sum_le_sum (s := Finset.univ) (fun k _ => mul_le_mul_of_nonneg_left
      (hv k) (hh k))
    simp only [mass,mul_add,Finset.sum_add_distrib,hg.left,hg.right,add_zero] at hle
    exact s.not_ge hle
  obtain ⟨k,hk⟩ := hn
  refine ⟨_,hg.neg,?_,k,neg_pos.mpr hk⟩
  simpa only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,neg_nonpos] using s.le

theorem less_sum (g : r → ℝ) {k : r} [DecidableEq r] (hk : 0 < g k) (f : r → ℝ) :
    (∑ i : {i // i ≠ k}, (1 - g i/g k) * f i) =
      (∑ i, f i) - (∑ i, g i * f i) / g k := by
  have he : (∑ i : {i // i ≠ k}, (1 - g i/g k) * f i) =
      ∑ i, (1-g i/g k)*f i := by
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
    intro i hi
    by_cases he : i = k
    · simp [he,div_self hk.ne']
    · exact False.elim (hi ⟨⟨i,he⟩,rfl⟩)
  rw [he]
  simp only [sub_mul,one_mul,div_mul_eq_mul_div,Finset.sum_sub_distrib,Finset.sum_div]

theorem remove {G : Gram} (P : r → Gram) (v : r → ℝ) (hp : G.Parts P)
    (h : 3 < Fintype.card r) (hv : ∀ i, v i ≤ (P i).mass) [DecidableEq r] :
    ∃ (k : r) (x : {i // i ≠ k} → ℝ) (hx : ∀ i, 0 ≤ x i),
      G.Parts (fun i : {i // i ≠ k} => (P i).scale (x i) (hx i)) ∧
        (∑ i, v i) ≤ (∑ i : {i // i ≠ k}, x i * v i) := by
  obtain ⟨g,hg,hs,i,hi⟩ := orient P v h hv
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ g ⟨i,Finset.mem_univ _⟩
  have ht := hi.trans_le (hk i (Finset.mem_univ _))
  let x := fun j : {j // j ≠ k} => 1 - g j/g k
  have hx j : 0 ≤ x j := sub_nonneg.mpr ((div_le_one ht).mpr (hk j (Finset.mem_univ _)))
  refine ⟨k,x,hx,⟨?_,?_,?_⟩,?_⟩
  · simpa only [scale,x,hg.left,zero_div,sub_zero,hp.left] using
      (less_sum g ht (fun j => (P j).a)).symm
  · simpa only [scale,x,hg.right,zero_div,sub_zero,hp.right] using
      (less_sum g ht (fun j => (P j).b)).symm
  · simpa only [scale,x,hg.cross,zero_div,sub_zero,hp.cross] using
      (less_sum g ht (fun j => (P j).c)).symm
  · unfold x
    rw [less_sum g ht]
    linarith [div_nonpos_of_nonpos_of_nonneg hs ht.le]

end Gram

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
