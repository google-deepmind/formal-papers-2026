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

public import Papers.quantum_learning_and_measurement.ResetBridgePhysical
public import Papers.quantum_learning_and_measurement.FisherProduct

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Classical outcome laws inside an archive

Every finite randomized post-processing can be realized by a terminal
binary measurement. The retained old outcome may be measured jointly
with each fresh block at the end.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

open scoped Kronecker
namespace Archive

variable {n α β γ ι : Type} [Fintype n] [DecidableEq n]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype ι]
variable {V : Submodule ℝ (Mat n)} {X Y E R : Mat n} {M : ℕ}

open Records
variable {Ω Δ Ψ : Type} [Fintype Ω] [Fintype Δ] [Fintype Ψ]
variable {L : Set (List ℕ)} {l : List ℕ}


/-- `Block` is given by `∃ H : Ω → Mat (Fin M → n), (∀ j, (H j).PosSemidef) ∧ normalized V (∑ j, H
j) ∧ ∀ X, proc V X → ∀ j, p X j = rp (H j) (copies M X)`. -/
def Block (V : Submodule ℝ (Mat n)) (M : ℕ) (p : Mat n → Ω → ℝ) : Prop :=
  ∃ H : Ω → Mat (Fin M → n), (∀ j, (H j).PosSemidef) ∧ normalized V (∑ j, H j) ∧
    ∀ X, proc V X → ∀ j, p X j = rp (H j) (copies M X)

theorem Block.read [Nonempty Ω] {p : Mat n → Ω → ℝ} (hp : Block V M p) :
    ∃ (B : Mat (Fin M → n)) (F : Ω → Mat (Fin M → n)), normalized V (Bᴴ * B) ∧
      (∀ j, (F j).PosSemidef) ∧ (∑ j, F j) = 1 ∧
      ∀ X, proc V X → ∀ j, p X j = rp (F j) (output B X) := by
  obtain ⟨H,hh,ht,h⟩ := hp
  let B := CFC.sqrt (∑ i, H i)
  have he : Bᴴ*B = ∑ i, H i := by
    have hb : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    rw [hb.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ (effects_psd hh).nonneg
  obtain ⟨F,hf,h1,hF⟩ := receiver hh he
  refine ⟨B,F,he.symm ▸ ht,hf,h1,?_⟩
  intro X hx j
  rw [h _ hx,← hF,rp,rp,output,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm Bᴴ]
  simp only [Matrix.mul_assoc]

theorem Block.reports {H : Ω → Mat n} (hH : ∀ i, (H i).PosSemidef)
    (hT : tester V (∑ i, H i)) (M : ℕ) :
    Block V M (repetitions M H) :=
  ⟨independent M H,independent_psd _ hH,independent_normalized _ hT,
    fun _ hx y => (independent_weight hx.1 hH y).symm⟩

theorem Block.control {W : Mat n} {u : ℂ} (hw : cross V W) (hu : u * conj u = 1) (M : ℕ) :
    Block V M (fun X => bit (chance W u M X)) := by
  obtain ⟨F,G,hf,hg,hb⟩ := hw
  obtain ⟨hh,hk,ht⟩ := quadrature_joint M hf hg hb hu
  let H := quadrature (copies M F) (copies M W) (copies M G) u
  let K := quadrature (copies M F) (copies M W) (copies M G) (-u)
  refine ⟨fun i => if i then H else K,?_,?_,?_⟩
  · rintro (_|_)
    · exact hk
    · exact hh
  · simpa [Fintype.sum_bool,H,K] using ht
  intro X hx j
  cases j
  · change 1 - chance W u M X = rp K (copies M X)
    rw [chance,show K = quadrature _ _ _ (-u) from rfl,quadrature_probability M hf hg hx,neg_mul,
        Complex.neg_re]
    ring
  · exact (quadrature_probability M hf hg hx W u).symm

omit [Fintype α] [Fintype β] in
lemma paired_effect {E : ι → Mat α} {F : Ω → Mat β}
    (he : (∑ i, E i) = 1) (hf : (∑ j, F j) = 1) :
    (∑ x : ι × Ω, E x.1 ⊗ₖ F x.2) = 1 := by
  rw [← one_kronecker_one,← he,← hf]
  ext x y
  simp only [Fintype.sum_prod_type,Matrix.sum_apply,kroneckerMap_apply,Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_comm

omit [DecidableEq α] [DecidableEq β] in
lemma paired_reading {E Z : Mat α} (he : E.PosSemidef) (hz : Z.PosSemidef) (F Y : Mat β) :
    rp (E ⊗ₖ F) (Z ⊗ₖ Y) = rp E Z * rp F Y := by
  rw [rp,← mul_kronecker_mul,trace_kronecker,← trace_re_eq he hz,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

theorem weighted_readout {E : ι → Mat α} (he : ∀ i, (E i).PosSemidef) (h₁ : (∑ i, E i) = 1)
    {f : ι → ℝ} (hf : ∀ i, |f i| ≤ 1) :
    Readout (fun Z => ∑ i, rp (E i) Z * f i) := by
  let H := fun i => ((1 + f i)/2) • E i
  let K := fun i => ((1 - f i)/2) • E i
  refine ⟨∑ i,H i,∑ i,K i,effects_psd fun i => (he i).smul ?_,
    effects_psd fun i => (he i).smul ?_,?_,?_⟩
  · linarith [(abs_le.mp (hf i)).1]
  · linarith [(abs_le.mp (hf i)).2]
  · rw [← Finset.sum_add_distrib,← h₁]
    exact Finset.sum_congr rfl fun i _ => by
      rw [show H i + K i = _ from (add_smul _ _ _).symm,
        show (1 + f i)/2 + (1 - f i)/2 = 1 by ring,one_smul]
  · intro Z
    rw [rp_comm,rp_sum,rp_comm _ Z,rp_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [rp_comm (E i),show H i = ((1 + f i)/2) • E i from rfl,
        show K i = ((1 - f i)/2) • E i from rfl,rp_smul,rp_smul]
      ring

/-- `Fixed` has type `Prop` in classical outcome laws inside an archive. -/
def Fixed (V : Submodule ℝ (Mat n)) (l : List ℕ) (p : Mat n → Ω → ℝ) : Prop :=
  ∀ {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] {L : Set (List ℕ)}
    {E : ι → Mat α} {f : ι → Ω → ℝ}, l ∈ L →
    (∀ i, (E i).PosSemidef) → (∑ i,E i) = 1 → (∀ i y, |f i y| ≤ 1) →
    ∃ P : Mat n → Mat α → ℝ, Plan V L P ∧ ∀ X, proc V X → ∀ Z, Z.PosSemidef →
      P X Z = ∑ i, rp (E i) Z * avg (p X) (f i)

theorem Fixed.start [Unique Ω] {p : Mat n → Ω → ℝ} (hp : ∀ X y, p X y = 1) :
    Fixed V [] p := by
  intro α ι _ _ _ L E f h he h₁ hf
  refine ⟨_,Plan.finish h (weighted_readout he h₁ (fun i => hf i default)),?_⟩
  intro X _ Z _
  simp only [avg,Fintype.sum_unique,hp,one_mul]

end Archive
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
