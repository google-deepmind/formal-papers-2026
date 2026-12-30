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

public import Papers.quantum_learning_and_measurement.StopBridgeWeighted
public import Papers.quantum_learning_and_measurement.StopBridgeStinespring

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] in
theorem sum_positive [Finite ι] [Finite κ] {X : Mat ι} {Y : Mat κ} (hx : X.PosSemidef) (hy :
    Y.PosSemidef) :
    (Matrix.fromBlocks X 0 0 Y).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  obtain ⟨U,hu⟩ := Phase.Operations.thin_gram hx
  obtain ⟨V,hv⟩ := Phase.Operations.thin_gram hy
  have hp := Matrix.posSemidef_conjTranspose_mul_self (Matrix.fromBlocks U 0 0 V)
  simpa [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,hu,hv] using hp

omit [Fintype ι] in
theorem one_window : Window (1 : Mat ι) := by
  constructor
  · have he : (1 : Mat ι) - (1/2 : ℂ) • 1 = (1-(1/2 : ℂ)) • (1 : Mat ι) := by
      rw [sub_smul,one_smul]
    rw [he]
    exact Matrix.PosSemidef.one.smul (by rw [Complex.nonneg_iff]; norm_num)
  rw [two_smul,add_sub_cancel_right]
  exact Matrix.PosSemidef.one

omit [Fintype ι] [Fintype κ] in
theorem Window.sum [Finite ι] [Finite κ] {X : Mat ι} {Y : Mat κ} (hx : Window X) (hy : Window Y) :
    Window (Matrix.fromBlocks X 0 0 Y) := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  constructor
  · rw [← Matrix.fromBlocks_one (l:=ι) (m:=κ),Matrix.fromBlocks_smul,
      sub_eq_add_neg,Matrix.fromBlocks_neg,Matrix.fromBlocks_add]
    simpa only [smul_zero,neg_zero,zero_add,← sub_eq_add_neg] using
      sum_positive hx.lower hy.lower
  rw [← Matrix.fromBlocks_one (l:=ι) (m:=κ),Matrix.fromBlocks_smul,
    sub_eq_add_neg,Matrix.fromBlocks_neg,Matrix.fromBlocks_add]
  simpa only [smul_zero,neg_zero,zero_add,← sub_eq_add_neg] using
    sum_positive hx.upper hy.upper

omit [Fintype ι] [Fintype κ] in
theorem Window.reorder {X : Mat ι} (hx : Window X) (e : κ ↪ ι) :
    Window (X.submatrix e e) := by
  have hl := hx.lower.submatrix e
  have hu := hx.upper.submatrix e
  simp only [Matrix.submatrix_sub,Pi.sub_apply,Matrix.submatrix_smul,Pi.smul_apply,
    Matrix.submatrix_one e e.injective] at hl hu
  exact ⟨hl,hu⟩

/-- Fields of `Suitable` for the companion construction: `state`, `full`, `hermitian`, `balanced`,
`centered`, `stable`. -/
structure Suitable (C : Mat n) (H : ι → Mat n) : Prop where
  /-- `Suitable.state` has type `(C*Cᴴ).trace = 1`. -/
  state : (C*Cᴴ).trace = 1
  /-- `Suitable.full` has type `(C*Cᴴ).PosDef`. -/
  full : (C*Cᴴ).PosDef
  /-- `Suitable.hermitian` has type `∀ i, (H i).IsHermitian`. -/
  hermitian : ∀ i, (H i).IsHermitian
  /-- `Suitable.balanced` has type `∑ i, H i * H i = (Fintype.card ι : ℂ) • (1 : Mat n)`. -/
  balanced : ∑ i, H i * H i = (Fintype.card ι : ℂ) • (1 : Mat n)
  /-- `Suitable.centered` has type `∀ i, (C*Cᴴ*H i).trace = 0`. -/
  centered : ∀ i, (C*Cᴴ*H i).trace = 0
  /-- `Suitable.stable` has type `Window (gram (C*Cᴴ) H)`. -/
  stable : Window (gram (C*Cᴴ) H)

theorem Suitable.relabel {C : Mat n} {H : ι → Mat n} (hs : Suitable C H) (e : κ ≃ ι) :
    Suitable C (H ∘ e) := by
  refine ⟨hs.state,hs.full,fun i => hs.hermitian _,?_,fun i => hs.centered _,
    hs.stable.reorder e.toEmbedding⟩
  change ∑ i, H (e i) * H (e i) = _
  rw [Equiv.sum_comp e (fun i => H i * H i),hs.balanced,Fintype.card_congr e]

end Phase.EchoMemory.Probes
end

end Papers.quantum_learning_and_measurement
