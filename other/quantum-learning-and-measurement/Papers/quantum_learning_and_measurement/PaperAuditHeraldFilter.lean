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

public import Papers.quantum_learning_and_measurement.PaperAuditHeraldLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A continuously adjustable measurement on the two qutrits
-/

noncomputable section
namespace QuantumLearning.GateTetra.Herald

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

/-- The parameter u attenuates the common component of the four states. -/
def receiver (u : ℝ) := GateTetra.col (u/(2*b)) (a/c)

/-- `conclusive` is given by `receiver u * P g * (receiver u)ᴴ`. -/
def conclusive (u : ℝ) (g : Label) : Mat Port :=
  receiver u * P g * (receiver u)ᴴ

/-- `inconclusive` is given by `1 - receiver u * (receiver u)ᴴ`. -/
def inconclusive (u : ℝ) := 1 - receiver u * (receiver u)ᴴ

lemma cross (u : ℝ) (g k : Label) :
    ((receiver u)ᴴ * post) g k = if g = k then (((u+3*c)/2:ℝ):ℂ) else (((u-c)/2:ℝ):ℂ) := by
  rw [receiver,post,output,column_inner]
  have hp : 0 < b := by norm_num [b,a]
  have hb : u/(2*b)*b = u/2 := by field_simp
  have he : (a/c)*(2*a)*(1-a^2) = 3*c/2 := by
    have hh := c_sq
    unfold b at hh
    have hn := positive_c
    field_simp
    linarith
  split <;> congr 1 <;> linarith only [hb,he]

lemma gram_deficit (u : ℝ) :
    1 - (receiver u)ᴴ * receiver u =
      (1/4-(u/(2*b))^2:ℝ) • vecMulVec (fun _ : Label => (1:ℂ)) (star (fun _ => 1)) := by
  rw [← orthogonal]
  ext i j
  simp only [receiver,frame,Matrix.sub_apply,column_inner,Matrix.smul_apply,vecMulVec_apply,
    Pi.star_apply,star_one,mul_one,Complex.real_smul]
  push_cast
  ring

lemma gram_positive {u : ℝ} (hu : u ∈ Icc (0 : ℝ) b) :
    (1 - (receiver u)ᴴ * receiver u).PosSemidef := by
  have hb : 0 < b := by norm_num [b,a]
  have h0 := hu.1
  have ht : u/(2*b) ≤ 1/2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [hu.2]
  have hs := pow_le_pow_left₀ (by positivity) ht 2
  rw [gram_deficit]
  exact (posSemidef_vecMulVec_self_star _).smul (by linarith only [hs] : 0 ≤ 1/4-(u/(2*b))^2)

lemma transfer {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℂ} (ha : (1 - Aᴴ * A).PosSemidef) :
    (1 - A * Aᴴ).PosSemidef := by
  have he : (1 - A*Aᴴ)ᴴ * (1 - A*Aᴴ) + A * (1 - Aᴴ*A) * Aᴴ = 1 - A*Aᴴ := by
    simp only [conjTranspose_sub,conjTranspose_mul,conjTranspose_one,conjTranspose_conjTranspose,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
    abel
  exact he ▸ (posSemidef_conjTranspose_mul_self _).add (ha.mul_mul_conjTranspose_same _)

theorem final_measurement {u : ℝ} (hu : u ∈ Icc (0 : ℝ) b) :
    (∀ g, (conclusive u g).PosSemidef) ∧ (inconclusive u).PosSemidef ∧
      (∑ g, conclusive u g) + inconclusive u = 1 := by
  refine ⟨fun g => (valid_P g).mul_mul_conjTranspose_same _,transfer (gram_positive hu),?_⟩
  simp only [conclusive,inconclusive,← Matrix.sum_mul,← Matrix.mul_sum,add_P,Matrix.mul_one]
  abel

end QuantumLearning.GateTetra.Herald
end

end Papers.quantum_learning_and_measurement
