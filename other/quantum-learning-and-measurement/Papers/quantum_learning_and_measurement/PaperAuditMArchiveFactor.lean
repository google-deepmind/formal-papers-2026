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

public import Papers.quantum_learning_and_measurement.ResetBridgeArchive
public import Papers.quantum_learning_and_measurement.ResetBridgeSpectral
public import Papers.quantum_learning_and_measurement.ResetBridgeOutputMixed

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! D157. A completely positive output with total effect F factors through
the square-root output. We extend the decoder to a channel on the entire space,
including the orthogonal complement of the support of F. -/

open Matrix
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.Reset
    QuantumLearning.Reset.Output

noncomputable section
namespace QuantumLearning.PaperAudit.Middle.ArchiveFactor

variable {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι]
variable {K : ι → Matrix β α ℂ} {F S G : Mat α}

omit [DecidableEq β] in
omit [DecidableEq α] in
private lemma supported (hF : ∑ i, (K i)ᴴ * K i = F) (hS : S * S = F)
    (hG : S * G * S = S) (i : ι) : K i * G * S = K i := by
  classical
  let P := 1 - G * S
  have hz : S * P = 0 := by
    rw [show P = 1 - G * S from rfl, Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hG,sub_self]
  have hs : ∑ j, (K j * P)ᴴ * (K j * P) = 0 := by
    calc
      _ = Pᴴ * (∑ j, (K j)ᴴ * K j) * P := by
        simp only [Matrix.mul_sum,Matrix.sum_mul,conjTranspose_mul,Matrix.mul_assoc]
      _ = 0 := by rw [hF,← hS,Matrix.mul_assoc,Matrix.mul_assoc,hz,Matrix.mul_zero,Matrix.mul_zero]
  have hi : (K i * P)ᴴ * (K i * P) = 0 :=
    le_antisymm ((Finset.single_le_sum (f := fun j => (K j * P)ᴴ * (K j * P))
      (fun j _ => (posSemidef_conjTranspose_mul_self _).nonneg)
      (Finset.mem_univ i)).trans_eq hs) (posSemidef_conjTranspose_mul_self _).nonneg
  have hi' := Matrix.conjTranspose_mul_self_eq_zero.mp hi
  unfold P at hi'
  rwa [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero,eq_comm] at hi'

omit [DecidableEq β] in
theorem decoder [Nonempty β] (hF : ∑ i, (K i)ᴴ * K i = F) :
    ∃ C : ι ⊕ (β × α) → Matrix β α ℂ,
      (∑ i, (C i)ᴴ * C i) = 1 ∧
      ∀ X, channelMap C (CFC.sqrt F * X * CFC.sqrt F) = channelMap K X := by
  classical
  let S := CFC.sqrt F
  have hf : F.PosSemidef := hF ▸
    posSemidef_sum _ fun i _ => posSemidef_conjTranspose_mul_self (K i)
  have hs : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg F)).isHermitian
  have he : S*S = F := CFC.sqrt_mul_sqrt_self _ hf.nonneg
  obtain ⟨G,hg,hc,hg'⟩ := commuting_inverse hs
  let P := 1 - G * S
  have hp : Pᴴ = P := by
    unfold P
    rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,hg.eq,hs.eq,hc]
  have hz : P * S = 0 := by
    unfold P
    rw [Matrix.sub_mul,Matrix.one_mul,←hc,hg',sub_self]
  have hp' : Pᴴ * P = P := by
    rw [hp]
    change P * (1 - G*S) = P
    rw [Matrix.mul_sub,Matrix.mul_one,←hc,←Matrix.mul_assoc,hz,Matrix.zero_mul,sub_zero]
  let j := Classical.arbitrary β
  let Q : Mat β := Matrix.single j j 1
  have hq : (Q * Qᴴ).trace = 1 := by
    simp [Q]
  let B (i : ι) := K i * G
  let C := Sum.elim B (returner Q P)
  have hb : ∑ i, (B i)ᴴ * B i = G*S := by
    calc
      _ = G * (∑ i, (K i)ᴴ * K i) * G := by
        simp only [B, Matrix.mul_sum, Matrix.sum_mul,conjTranspose_mul,hg.eq,Matrix.mul_assoc]
      _ = G*S := by rw [hF,←he,←Matrix.mul_assoc,hc.symm,hg',hc]
  refine ⟨C,?_,fun X => ?_⟩
  · rw [Fintype.sum_sum_type]
    change (∑ i, (B i)ᴴ * B i) + (∑ i, (returner Q P i)ᴴ * returner Q P i) = _
    rw [hb,mixed_gram,hq,one_smul,hp']
    exact add_sub_cancel _ _
  · rw [channelMap,Fintype.sum_sum_type]
    change channelMap B (S*X*S) + channelMap (returner Q P) (S*X*S) = _
    rw [mixed_map,hp',←Matrix.mul_assoc,←Matrix.mul_assoc,hz,Matrix.zero_mul,Matrix.zero_mul,
      trace_zero,zero_smul,add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : B i * S = K i := supported hF he hg' i
    have hi' : S * (B i)ᴴ = (K i)ᴴ := by rw [←hi,conjTranspose_mul (B i) S,hs.eq]
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,hi,Matrix.mul_assoc,hi']

omit [DecidableEq β] in
theorem block [Nonempty β] {n : Type} [Fintype n] [DecidableEq n]
    {V : Submodule ℝ (Mat n)} {m : ℕ} {F : Mat (Fin m → n)}
    {B : ι → Matrix β (Fin m → n) ℂ}
    (hF : ∑ i, (B i)ᴴ * B i = F) (hn : normalized V F) :
    ∃ C : ι ⊕ (β × (Fin m → n)) → Matrix β (Fin m → n) ℂ,
      (∑ i, (C i)ᴴ * C i) = 1 ∧ ∀ X, proc V X →
        (Archive.output (CFC.sqrt F) X).PosSemidef ∧
        (Archive.output (CFC.sqrt F) X).trace = 1 ∧
        channelMap C (Archive.output (CFC.sqrt F) X) = channelMap B (copies m X) := by
  classical
  obtain ⟨C,hc,he⟩ := decoder hF
  have hf : F.PosSemidef := hF ▸
    posSemidef_sum _ fun i _ => posSemidef_conjTranspose_mul_self (B i)
  have hs := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg F)).isHermitian
  have ht : normalized V ((CFC.sqrt F)ᴴ * CFC.sqrt F) := by
    rwa [hs.eq,CFC.sqrt_mul_sqrt_self _ hf.nonneg]
  refine ⟨C,hc, fun X hx => ⟨Archive.output_psd _ hx.1,Archive.output_trace ht hx,?_⟩⟩
  rw [Archive.output,hs.eq,he]

end QuantumLearning.PaperAudit.Middle.ArchiveFactor

end

end Papers.quantum_learning_and_measurement
