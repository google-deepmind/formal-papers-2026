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

public import Papers.quantum_learning_and_measurement.UnitaryScore
public import Papers.quantum_learning_and_measurement.UnitaryDesign

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Attainment with the stated number of persistent quantum levels
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open Phase.VectorMemory

variable {r p m h : ℕ} {D : Matrix (Fin r) (Fin p) ℝ} {K : MatrixPath r p}
  {E F H J : Type} [Fintype E] [DecidableEq E] [Fintype H] [Fintype J]

variable {d : ℕ}

theorem restore {P : (Fin p → ℝ) → H → ℝ} {T : Fin r → H → ℝ}
    {G : Matrix (Fin h) (Fin p) ℝ} (B : Matrix (Fin h) (Fin r) ℝ)
    (hg : B * (((2 : ℝ) * m) • D) = G)
    (he : Estimates P T D ((1 / (4 * (f r (min r (d - 1)) m / r)) : ℝ) • 1)) :
    Estimates P (mix (((2:ℝ)*m) • B) T) G (loss m r d • (B * Bᵀ)) := by
  have h := he.transform (((2:ℝ)*m) • B)
  rw [← hg, Matrix.mul_smul]
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.transpose_smul,
      Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul] at h
  convert h using 2
  unfold loss
  simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
  ring

/-- The apparatus implements K at every step, carries only E between
calls, reads a fixed final basis and assigns zero on stopped paths. -/
def Attains (K : MatrixPath r p) (d m : ℕ) (G : Matrix (Fin h) (Fin p) ℝ)
    (V : Matrix (Fin h) (Fin h) ℝ) : Prop :=
  ∃ (E H F : Type) (_e : Fintype E) (_de : DecidableEq E) (_h : Fintype H)
      (_f : Fintype F) (Y : H → (Fin p → ℝ) → F → ℂ)
      (T : Fin h → Option (H × F) → ℝ),
    Fintype.card E ≤ d ∧ Meter K m E Y ∧
    (∀ θ, (∀ y, 0 ≤ completeLaw Y θ y) ∧ ∑ y, completeLaw Y θ y = 1) ∧
    completeLaw Y 0 none = 0 ∧ (∀ j, T j none = 0) ∧ Estimates (completeLaw Y) T G V

theorem Adapted.attains {G : Matrix (Fin h) (Fin p) ℝ}
    (hk : Adapted K D) (hr : 0 < r) (hd : 0 < d) (hm : 0 < m)
    (B : Matrix (Fin h) (Fin r) ℝ) (hg : B * (((2 : ℝ) * m) • D) = G) :
    Attains K d m G (loss m r d • (B * Bᵀ)) := by
  obtain ⟨E,hE,de,hc,H,F,hH,hF,Y,a,b,hY,hb,hx⟩ := hk.design hr hd m
  have hy : Readout D Y a b := ⟨hx⟩
  have hq : 0 < f r (min r (d-1)) m / r := div_pos (f_pos hr hm _) (by positivity)
  refine ⟨E,H,F,hE,de,hH,hF,Y,_,hc,hY,hY.valid hk,hy.no_loss hb,?_,
    restore B hg (hy.estimates hb hq)⟩
  intro j
  simp [mix,settle]

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
