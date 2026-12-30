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

public import Papers.quantum_learning_and_measurement.StopBridgeCutsPromise

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}

/-- `slab` is given by `Matrix.of fun s t : D => A (s,i) (t,j)`. -/
def slab (A : Mat (D × E)) (i j : E) := Matrix.of fun s t : D => A (s,i) (t,j)

omit [DecidableEq D] [Fintype D] [DecidableEq E] [Fintype E] in
theorem slab_apply (A : Mat (D × E)) (i j : E) (s t : D) :
    slab A i j s t = A (s,i) (t,j) := rfl

omit [DecidableEq D] [DecidableEq E] [Fintype E] in
theorem slab_trace (A : Mat (D × E)) (i j : E) :
    (slab A i j).trace = traceOut A i j := rfl

omit [DecidableEq D] in
theorem slab_product (A : Mat (D × E)) (P : Mat D) (i j : E) :
    slab (extended E P * A * extended E P) i j = P * slab A i j * P := by
  ext s t
  simp [slab,extended,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    mul_ite,ite_mul]

omit [Fintype E] in
theorem projection_mean [Nonempty D] (h : TwoDesign q v) :
    ∑ x, (q x:ℂ) • projection E (v x) = (dim D:ℂ)⁻¹ • (1:Mat (D × E)) := by
  rw [← one_kronecker_one (m:=D) (n:=E),← smul_kronecker,← h.mean]
  ext ⟨i,j⟩ ⟨s,t⟩ : 1
  simp only [projection,extended,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    kroneckerMap_apply,Finset.sum_mul,mul_assoc]

theorem projection_twirl (h : TwoDesign q v) (A : Mat (D × E)) :
    ∑ x, (q x:ℂ) • (projection E (v x) * A * projection E (v x)) =
      (den D : ℂ)⁻¹ • (A + ((1:Mat D) ⊗ₖ traceOut A)) := by
  ext ⟨s,i⟩ ⟨t,j⟩ : 1
  have he := congrArg (fun B => B s t) (h.twirl (slab A i j))
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,slab_trace] at he
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,kroneckerMap_apply]
  simp_rw [← slab_product A _ i j] at he
  rw [mul_comm ((1:Mat D) s t)]
  exact he

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
