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

public import Papers.quantum_learning_and_measurement.PaperAuditSeveralCompact
public import Papers.quantum_learning_and_measurement.PaperAuditSeveralCover

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One recorded random choice gives information on all of the selected axes
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {p d : ℕ} {Ω : Type} [Fintype Ω] {Q : Ω → Params p → ℝ}
    {Z : Fin d → Ω → ℝ} {W : Matrix (Fin d) (Fin d) ℝ}

/-- `slopesOf` is given by `Matrix.of fun i j => z i (axis j)`. -/
def slopesOf (z : Fin d → (Params p →L[ℝ] ℝ)) : Matrix (Fin d) (Fin p) ℝ :=
  Matrix.of fun i j => z i (axis j)

lemma along (z : Fin d → (Params p →L[ℝ] ℝ)) (i : Fin d) :
    coordinate (slopesOf z) i = z i := by
  ext v
  change (fun j => z i (axis j)) ⬝ᵥ v = _
  rw [dotProduct_comm]
  exact decompose v (z i)

theorem rich (hq : StopBridge.Law Q)
    {z : Fin d → (Params p →L[ℝ] ℝ)}
    (hj : Centered Q Z (slopesOf z) W)
    {k : ℝ} (hk : 0 ≤ k) (hw : W ≤ k • (1 : Matrix (Fin d) (Fin d) ℝ)) (v : Params p) :
    ∑ i, (z i v)^2 ≤ k * StopFilter.information (observe v Q) := by
  let x := fun i => z i v
  have hh := hj.transform (singleRow x)
  have hu : StopBridge.LawBound Q (fun t => StopFilter.information (observe t Q)) :=
    ⟨hq,fun _ => le_rfl⟩
  have ht := hu.score (hh.response 0) v
  have h1 : slopesOf z *ᵥ v = x := by
    ext i
    exact congrArg (fun f : Params p →L[ℝ] ℝ => f v) (along z i)
  have h2 : x ⬝ᵥ x = ∑ i, (z i v)^2 := by simp only [dotProduct,x,pow_two]
  have he : coordinate (singleRow x * slopesOf z) 0 v = x ⬝ᵥ x := by
    rw [coordinate_apply,← Matrix.mulVec_mulVec,h1]
    rfl
  rw [he,hh.risk,singleRow_diagonal,h2] at ht
  have hp := projected hw x
  rw [one_mulVec,h2] at hp
  exact cancel (hq.smooth v).information_nonneg hk (by positivity) ht hp

end QuantumLearning.Several.Fisher
end

end Papers.quantum_learning_and_measurement
