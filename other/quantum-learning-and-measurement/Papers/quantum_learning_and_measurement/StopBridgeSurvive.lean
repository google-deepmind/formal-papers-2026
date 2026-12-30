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

public import Papers.quantum_learning_and_measurement.StopBridgeKeepLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}
open Phase.UnitaryMemory

open QuantumLearning.CombFactor

variable {r t s m : ℕ} {H B R : Type} [Fintype H] [Fintype B] [Fintype R]
  {ks : List ℕ} {K : MatrixPath p r} {D : Matrix (Fin p) (Fin r) ℝ}
  {X : H → Params r → Direction t → ℂ}
variable {n q : Type} [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
  {W : Matrix (n × q) (Direction p) ℂ}
  {f : Params r → Mat n} {A : Option (Fin r) → Mat n}

variable {Y : H → Params r → Direction 0 → ℂ} {u : H → ℝ} {b : H → Profile p}

theorem survival_estimates {q : ℝ} (hc : Columns q u b) (hq : 0 < q)
    (hy : ∀ a, RealResponse D (Y a) (u a • basis none)
      (fun i => b a i • basis none)) :
    survivalLaw Y 0 none = 0 ∧
    Estimates (survivalLaw Y) (settle (scaledCol q u b)) D ((1/(4*q) : ℝ) • 1) := by
  have hn (a) : ‖Y a 0 none‖^2 = u a ^ 2 := by
    simp [(hy a).nominal,Complex.norm_real,Real.norm_eq_abs,basis]
  refine ⟨by simp only [survivalLaw,hn,hc.mass,sub_self],?_,?_,?_⟩
  · intro i
    rw [Fintype.sum_option]
    simp only [settle,survivalLaw,mul_zero,zero_add,hn]
    exact hc.zeroMean i
  · intro i j
    rw [Fintype.sum_option]
    simp only [settle,survivalLaw,mul_zero,zero_add,hn]
    exact hc.cov hq i j
  intro i j
  have hd := HasDerivAt.fun_sum (u:=univ)
    (fun a _ => ((hy a).outcome j none).mul_const (scaledCol q u b i a))
  simp only [Pi.smul_apply,smul_eq_mul,basis,ite_true,mul_one,hc.gain hq D i j] at hd
  simp only [Fintype.sum_option,settle,survivalLaw,mul_zero,zero_add]
  exact hd

/-- `multiplier` is given by `(p : ℝ) * ((ks.length+1 : ℕ) : ℝ)^2 / precision p ks`. -/
def multiplier (p : ℕ) (ks : List ℕ) : ℝ :=
  (p : ℝ) * ((ks.length+1 : ℕ) : ℝ)^2 / precision p ks

theorem multiplier_pos (hp : 0 < p) (ks : List ℕ) : 0 < multiplier p ks :=
  div_pos (by positivity) (precision_pos hp ks)

theorem restore {h : ℕ} {G : Matrix (Fin h) (Fin r) ℝ}
    {P : Params r → H → ℝ} {T : Fin p → H → ℝ}
    (M : Matrix (Fin h) (Fin p) ℝ)
    (hg : M * (((2 : ℝ) * ((ks.length + 1 : ℕ) : ℝ)) • D) = G)
    (he : Estimates P T D ((1 / (4 * (precision p ks / p)) : ℝ) • 1)) :
    Estimates P (mix (((2:ℝ)*((ks.length+1 : ℕ) : ℝ)) • M) T)
      G (multiplier p ks • (M * Mᵀ)) := by
  have hv := he.transform (((2:ℝ)*((ks.length+1 : ℕ) : ℝ)) • M)
  rw [← hg,Matrix.mul_smul]
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.transpose_smul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul] at hv
  convert hv using 2
  unfold multiplier
  simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
  ring

end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
