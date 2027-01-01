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

public import Papers.quantum_learning_and_measurement.StopBridgeDiagonal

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

/-- Fields of `OffDiagonal` for the companion construction: `hermitian`, `balanced`, `hollow`,
`orthogonal`. -/
structure OffDiagonal (H : ι → Mat n) : Prop where
  /-- `OffDiagonal.hermitian` has type `∀ i, (H i).IsHermitian`. -/
  hermitian : ∀ i, (H i).IsHermitian
  /-- `OffDiagonal.balanced` has type `∑ i, H i * H i = (Fintype.card ι : ℂ) • (1 : Mat n)`. -/
  balanced : ∑ i, H i * H i = (Fintype.card ι : ℂ) • (1 : Mat n)
  /-- `OffDiagonal.hollow` has type `∀ i x, H i x x = 0`. -/
  hollow : ∀ i x, H i x x = 0
  /-- `OffDiagonal.orthogonal` has type `∀ i j, hs (H i) (H j) = if i = j then (Fintype.card n :
  ℂ) else 0`. -/
  orthogonal : ∀ i j, hs (H i) (H j) = if i = j then (Fintype.card n : ℂ) else 0

/-- Fields of `Window` for the companion construction: `lower`, `upper`. -/
structure Window (X : Mat ι) : Prop where
  /-- `Window.lower` has type `(X - (1/2 : ℂ) • (1 : Mat ι)).PosSemidef`. -/
  lower : (X - (1/2 : ℂ) • (1 : Mat ι)).PosSemidef
  /-- `Window.upper` has type `((2 : ℂ) • (1 : Mat ι) - X).PosSemidef`. -/
  upper : ((2 : ℂ) • (1 : Mat ι) - X).PosSemidef

omit [Fintype ι] in
theorem Window.definite {X : Mat ι} (hw : Window X) : X.PosDef := by
  have ht := (Matrix.PosDef.one (n:=ι) (R:=ℂ)).smul (show 0 < (1/2 : ℂ) by
    rw [Complex.pos_iff]; norm_num)
  simpa only [add_sub_cancel] using ht.add_posSemidef hw.lower

variable {H : ι → Mat n}

/-- `slice` is given by `Matrix.of fun y i => H i y x`. -/
def slice (H : ι → Mat n) (x : n) : Matrix n ι ℂ := Matrix.of fun y i => H i y x

omit [Fintype ι] [DecidableEq ι] in
theorem expand_gram (hh : ∀ i, (H i).IsHermitian) (w : n → ℝ) :
    gram (pop w) H = ∑ x, (w x : ℂ) • ((slice H x)ᴴ * slice H x) := by
  ext i j
  simp only [gram,of_apply,Matrix.trace,diag_apply,pop,diagonal_mul]
  simp only [Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,conjTranspose_apply,slice,of_apply,(hh i).apply]

omit [Fintype ι] [DecidableEq ι] in
theorem gram_mono (hh : ∀ i, (H i).IsHermitian) {w z : n → ℝ}
    (hle : ∀ x, z x ≤ w x) : (gram (pop w) H - gram (pop z) H).PosSemidef := by
  rw [expand_gram hh,expand_gram hh,← Finset.sum_sub_distrib]
  apply Matrix.posSemidef_sum
  intro x _
  rw [← sub_smul,← Complex.ofReal_sub]
  apply (Matrix.posSemidef_conjTranspose_mul_self _).smul
  rw [Complex.nonneg_iff]
  exact ⟨sub_nonneg.mpr (hle x),rfl⟩

theorem OffDiagonal.uniform [Nonempty n] (hh : OffDiagonal H) (c : ℝ) :
    gram (pop fun _ => c / Fintype.card n) H = (c : ℂ) • (1 : Mat ι) := by
  have hd : pop (fun _ : n => c / Fintype.card n) =
      ((c : ℂ) / Fintype.card n) • (1 : Mat n) := by
    ext i j
    by_cases h : i = j <;> simp [pop,h]
  ext i j
  simp only [hd,gram,of_apply,Matrix.smul_mul,Matrix.one_mul,trace_smul,Matrix.smul_apply,
    smul_eq_mul,Matrix.one_apply]
  have he := hh.orthogonal i j
  rw [hs,(hh.hermitian i).eq] at he
  rw [he]
  split
  · rw [mul_one,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  simp

omit [DecidableEq κ] in
theorem OffDiagonal.window [Nonempty n] (hh : OffDiagonal H) (G : Groups n (Option κ)) :
    Window (gram (pop G.w) H) := by
  constructor
  · have ht := gram_mono hh.hermitian (z:=fun _ => (1/2 : ℝ) / Fintype.card n)
      (w:=G.w) (fun x => by rw [div_div]; exact (G.bounds x).1)
    rw [hh.uniform] at ht
    simpa using ht
  have ht := gram_mono hh.hermitian (w:=fun _ => (2 : ℝ) / Fintype.card n)
    (z:=G.w) (fun x => (G.bounds x).2)
  rw [hh.uniform] at ht
  simpa using ht

end Phase.EchoMemory.Probes
end

end Papers.quantum_learning_and_measurement
