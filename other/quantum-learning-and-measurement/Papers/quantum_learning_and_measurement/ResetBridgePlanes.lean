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

public import Papers.quantum_learning_and_measurement.ResetBridgeRays

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Affine upper certificates at a classical boundary
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P Q : Gram} {x d p : ℝ} {γ : Angle} {t : Tree}


/-- Fields of `Face` for affine upper certificates at a classical boundary: `A`, `B`, `E`. -/
structure Face where
  /-- `Face.A` has type `ℝ`. -/
  A : ℝ
  /-- `Face.B` has type `ℝ`. -/
  B : ℝ
  /-- `Face.E` has type `ℝ`. -/
  E : ℝ

namespace Face
variable {f g : Face}

/-- `amount` is given by `f.A*p - f.B*x - f.E*d`. -/
def amount (f : Face) (p d x : ℝ) := f.A*p - f.B*x - f.E*d
/-- `fee` is given by `f.amount G.mass G.bias G.link`. -/
def fee (f : Face) (G : Gram) := f.amount G.mass G.bias G.link

/-- `Bound` is given by `∀ G, t.value false false G ≤ f.fee G`. -/
def Bound (f : Face) (t : Tree) : Prop :=
  ∀ G, t.value false false G ≤ f.fee G

/-- `sample` is given by `∀ G : Gram, G.Represents 1 d x → t.value false false G ≤ v`. -/
def sample (t : Tree) (x d v : ℝ) : Prop :=
  ∀ G : Gram, G.Represents 1 d x → t.value false false G ≤ v

/-- `atPrior` is given by `sample t x d (f.amount 1 d x)`. -/
def atPrior (f : Face) (t : Tree) (x d : ℝ) : Prop := sample t x d (f.amount 1 d x)

lemma fee_eq (f : Face) (h : G.Represents p d x) : f.fee G = f.amount p d x := by
  rw [fee,h.1,h.2.1,h.2.2]

lemma fee_sum (f : Face) {ι : Type} [Fintype ι] {R : ι → Gram} (h : G.Parts R) :
    (∑ i, f.fee (R i)) = f.fee G := by
  simp only [fee,amount,Gram.mass,Gram.bias,Gram.link,h.left,h.right,h.cross,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum,mul_add,mul_sub]

lemma fee_split (f : Face) (h : G.Split P Q) : f.fee P+f.fee Q=f.fee G := by
  obtain ⟨hm,hd,hx⟩ := Gram.split_iff.mp h
  simp only [fee,amount,hm,hd,hx]
  ring

lemma fee_scale (f : Face) (G : Gram) {r : ℝ} (hr : 0 ≤ r) :
    f.fee (G.scale r hr) = r*f.fee G := by
  simp only [fee,amount,Gram.mass,Gram.bias,Gram.link,Gram.scale]
  ring

lemma erasure (hb : 0 ≤ f.B) (G : Gram) : f.fee (G.keep false) ≤ f.fee G := by
  have h : G.link ≤ (G.keep false).link :=
    mul_le_mul_of_nonneg_left (G.to_keep false).cross (by norm_num)
  unfold fee amount
  exact sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left h hb)) le_rfl

lemma from_unit (h : ∀ G : Gram, G.ClassicalPrior → G.mass = 1 →
    t.value false false G ≤ f.fee G) (G : Gram) (hr : G.ClassicalPrior) :
    t.value false false G ≤ f.fee G := by
  rcases G.mass_nonneg.eq_or_lt with he|hm
  · rw [Gram.mass_zero he.symm,Tree.at_zero]
    change (0:ℝ) ≤ f.A*(0+0)-f.B*(2*0)-f.E*(0-0)
    simp
  have hc : (G.scale G.mass⁻¹ (inv_nonneg.mpr hm.le)).ClassicalPrior :=
    Gram.scale_rank hr _
  have hv := h _ hc (by rw [Gram.scale_mass,inv_mul_cancel₀ hm.ne'])
  rw [Tree.scale_eq,fee_scale] at hv
  exact le_of_mul_le_mul_left hv (inv_pos.mpr hm)

theorem lift {m : Menu} {next : Fin m.L → Tree}
    (hb : 0 ≤ f.B) (h : ∀ G : Gram, G.ClassicalPrior → G.mass = 1 →
      (Tree.node m next).value false false G ≤ f.fee G) :
    f.Bound (Tree.node m next) := by
  intro G
  obtain ⟨P,q,hP,_,he⟩ := Tree.recursion m next false false G
  rw [he,← f.fee_sum hP]
  exact Finset.sum_le_sum fun i _ => (Tree.erase_before next _ (q i)).trans
    ((from_unit h _ (P i).erase_pure).trans (erasure hb _))

lemma sign (he : 0 ≤ f.E) (h : ∀ G : Gram, G.ClassicalPrior → G.mass = 1 →
    0 ≤ G.bias → t.value false false G ≤ f.fee G)
    (G : Gram) (hr : G.ClassicalPrior) (hm : G.mass = 1) :
    t.value false false G ≤ f.fee G := by
  rcases le_total 0 G.bias with hd|hd
  · exact h G hr hm hd
  have hg : G.Represents 1 G.bias G.link := ⟨hm,rfl,rfl⟩
  have h' := hg.swap
  have hp := h'.pure (by
    rw [neg_sq,← hm]
    exact Gram.pure_iff.mp hr)
  have hh := h G.swap hp h'.1 ((neg_nonneg.mpr hd).trans_eq h'.2.1.symm)
  rw [Tree.swap_eq,f.fee_eq h'] at hh
  rw [f.fee_eq hg]
  exact hh.trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
    (hd.trans (neg_nonneg.mpr hd)) he))

end Face
end Gap
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
