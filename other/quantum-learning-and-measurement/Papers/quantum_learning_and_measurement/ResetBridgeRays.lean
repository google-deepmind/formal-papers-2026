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

public import Papers.quantum_learning_and_measurement.ResetBridgeDivide

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A classical prior can only be split proportionally before the first call
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gram
variable {G H P Q : Gram} {p d x : ℝ}


lemma dual_ray (h : G.ClassicalPrior) (hm : G.mass = 1) (P : Gram) :
    G.bias*P.bias + G.link*P.link ≤ P.mass := by
  have he := pure_iff.mp h
  rw [hm,one_pow] at he
  refine le_of_sq_le_sq ?_ P.mass_nonneg
  linarith only [P.cone,sq_nonneg (G.bias*P.link-G.link*P.bias),
    congrArg (fun x => x*(P.bias^2+P.link^2)) he]

theorem Parts.ray {ι : Type} [Fintype ι] {R : ι → Gram}
    (h : G.Parts R) (hr : G.ClassicalPrior) (hm : G.mass = 1) (i : ι) :
    R i = G.scale (R i).mass (R i).mass_nonneg := by
  have he := pure_iff.mp hr
  rw [hm,one_pow] at he
  let f := fun j => (R j).mass - (G.bias*(R j).bias + G.link*(R j).link)
  have hf (j) : 0 ≤ f j := sub_nonneg.mpr (dual_ray hr hm _)
  have hd : (∑ j, (R j).bias) = G.bias := by
    simp only [bias,Finset.sum_sub_distrib,← h.left,← h.right]
  have hx : (∑ j, (R j).link) = G.link := by
    simp only [link,← Finset.mul_sum,← h.cross]
  have hs : (∑ j, f j) = 0 := by
    unfold f
    rw [Finset.sum_sub_distrib,h.relaxed.mass,hm,Finset.sum_add_distrib,← Finset.mul_sum,
      ← Finset.mul_sum,hd,hx]
    linarith only [he]
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hf j)).mp hs i (Finset.mem_univ _)
  unfold f at hi
  have hh : ((R i).bias-(R i).mass*G.bias)^2 + ((R i).link-(R i).mass*G.link)^2 ≤ 0 := by
    linarith only [(R i).cone,congrArg (fun x => x*(R i).mass^2) he,
      congrArg (· * (R i).mass) hi]
  have hg : G.Represents 1 G.bias G.link := ⟨hm,rfl,rfl⟩
  obtain ⟨h₁,h₂,h₃⟩ := hg.scale (R i).mass_nonneg
  refine coordinates_ext ?_ ?_ ?_
  · rw [h₁,mul_one]
  · rw [h₂]
    nlinarith only [hh,sq_nonneg ((R i).link-(R i).mass*G.link)]
  · rw [h₃]
    nlinarith only [hh,sq_nonneg ((R i).bias-(R i).mass*G.bias)]

end Gram

namespace Tree

variable {m : Menu} {next : Fin m.L → Tree}

lemma after_scale (next : Fin m.L → Tree) (a d : Bool) (G : Gram) (p : m.Path)
    {r : ℝ} (hr : 0 ≤ r) :
    after next a d (G.scale r hr) p = r*after next a d G p := by
  simp only [after,Gram.keep_scale,Gram.scale_schur,scale_eq,Finset.mul_sum]

theorem ray_max (next : Fin m.L → Tree) (a : Bool) {G : Gram}
    (hr : G.ClassicalPrior) (hm : G.mass = 1) :
    ∃ p : m.Path, (node m next).value a false G = after next a false G p := by
  obtain ⟨P,p,hP,hp,he⟩ := recursion m next a false G
  let f := fun i => after next a false G (p i)
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨p j,le_antisymm ?_ (single (hp j))⟩
  rw [he]
  refine le_trans ?_ (show (∑ i, (P i).mass*f j) ≤ f j by
    rw [← Finset.sum_mul,hP.relaxed.mass,hm,one_mul])
  refine Finset.sum_le_sum fun i hi => ?_
  rw [hP.ray hr hm i,after_scale,Gram.scale_mass,hm,mul_one]
  exact mul_le_mul_of_nonneg_left (hj i hi) (P i).mass_nonneg

theorem erase_before (next : Fin m.L → Tree) (G : Gram) (p : m.Path) :
    after next false false G p ≤ (node m next).value false false (G.keep false) := by
  refine le_trans ?_ (single (next := next) (G := G.keep false) (a := false) (d := false)
    (p := p) (fun he => (Bool.false_ne_true he).elim))
  simp only [after,Gram.keep_rank_one false G.erase_pure]
  exact le_rfl

end Tree
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
