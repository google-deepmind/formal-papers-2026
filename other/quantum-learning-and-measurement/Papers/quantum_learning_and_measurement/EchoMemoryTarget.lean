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

public import Papers.quantum_learning_and_measurement.EchoMemoryProduct

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Purified probe frames preserving an arbitrary input
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.EchoMemory

variable {a n r ι : Type} [DecidableEq a]

/-- Attach a pure state with amplitude matrix C to the input. -/
def attach (a : Type) [DecidableEq a] (C : Matrix n r ℂ) :
    Matrix (a × n × r) a ℂ :=
  of fun z x => (1 : Mat a) z.1 x * C z.2.1 z.2.2

variable [Fintype a] [Fintype n] [Fintype r]

lemma attach_gram (C D : Matrix n r ℂ) :
    (attach a C)ᴴ * attach a D = hs C D • (1 : Mat a) := by
  ext x y
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.smul_apply,smul_eq_mul]
  simp only [attach,of_apply,conjTranspose_apply,Matrix.one_apply,apply_ite star,
    star_zero,ite_mul,mul_ite,mul_one,one_mul,mul_zero,zero_mul]
  by_cases h : x = y
  · subst y
    simp [hs,Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type_right]
  simp [h,Ne.symm h]

lemma hs_act (C : Matrix n r ℂ) (A B : Mat n) :
    hs (A*C) (B*C) = (C*Cᴴ*(Aᴴ*B)).trace := by
  rw [hs,conjTranspose_mul,← Matrix.mul_assoc,trace_mul_cycle]
  simp only [Matrix.mul_assoc]

lemma hs_attach (C : Matrix n r ℂ) (A : Mat n) :
    hs (A*C) C = (C*Cᴴ*Aᴴ).trace := by
  rw [hs,conjTranspose_mul,trace_mul_cycle]

variable {C : Matrix n r ℂ}

lemma attach_isometry (hc : (C * Cᴴ).trace = 1) :
    (attach a C)ᴴ * attach a C = 1 := by
  rw [attach_gram,hs,trace_mul_comm,hc,one_smul]

variable [Fintype ι] [DecidableEq n]

/-- `gram` is given by `of fun i j => (ρ * (H i * H j)).trace`. -/
def gram (ρ : Mat n) (H : ι → Mat n) : Mat ι := of fun i j => (ρ * (H i * H j)).trace

/-- `kick` is given by `Complex.I • H`. -/
def kick (H : Mat n) : Mat n := Complex.I • H

omit [DecidableEq n] in
lemma kick_product {H : Mat n} (hh : H.IsHermitian) (K : Mat n) :
    (kick H)ᴴ * kick K = H * K := by
  rw [kick,kick,conjTranspose_smul,hh.eq,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Complex.star_def,Complex.conj_I,neg_mul,Complex.I_mul_I,neg_neg,one_smul]

lemma kick_balance {H : ι → Mat n} (hh : ∀ i, (H i).IsHermitian)
    (hb : ∑ i, H i * H i = (Fintype.card ι : ℂ) • (1 : Mat n)) :
    ∑ i, (kick (H i))ᴴ * kick (H i) = (Fintype.card ι:ℂ) • (1 : Mat n) := by
  simp only [fun i => kick_product (hh i) (H i),hb]

lemma gram_trace {H : ι → Mat n}
    (hb : ∑ i, H i * H i = (Fintype.card ι : ℂ) • (1 : Mat n))
    (hc : (C * Cᴴ).trace = 1) : (gram (C*Cᴴ) H).trace = Fintype.card ι := by
  simp only [gram,Matrix.trace,diag_apply,of_apply]
  change ∑ i, (C*Cᴴ*(H i*H i)).trace = _
  rw [← trace_sum,← Matrix.mul_sum,hb,Matrix.mul_smul,Matrix.mul_one,trace_smul,hc,
    smul_eq_mul,mul_one]

/-- The sensor hypotheses imply a full-rank frame for the target channel.
Positive definiteness is tested only on the active directions. -/
theorem probe_frame {H : ι → Mat n}
    (hc : (C * Cᴴ).trace = 1)
    (hh : ∀ i, (H i).IsHermitian)
    (hb : ∑ i, H i * H i = (Fintype.card ι : ℂ) • (1 : Mat n))
    (hz : ∀ i, (C * Cᴴ * H i).trace = 0)
    (hp : (gram (C * Cᴴ) H).PosDef) :
    Frame (attach a C) (fun i => attach a (kick (H i)*C)) := by
  refine Frame.of_gram (attach_isometry hc) ?_ ?_ hp (gram_trace hb hc)
  · intro i
    rw [attach_gram,hs_attach,kick,conjTranspose_smul,(hh i).eq,Matrix.mul_smul,
      trace_smul,hz,smul_zero,zero_smul]
  intro i j
  rw [attach_gram,hs_act,kick_product (hh i)]
  rfl


end Phase.EchoMemory
end

end Papers.quantum_learning_and_measurement
