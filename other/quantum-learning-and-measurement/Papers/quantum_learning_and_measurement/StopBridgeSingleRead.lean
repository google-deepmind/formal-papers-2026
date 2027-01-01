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

public import Papers.quantum_learning_and_measurement.StopBridgeSingleLinear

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
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}

namespace Build
open Bits
variable {B₀ C₀ Z₀ : Type} [Fintype B₀] [DecidableEq B₀] [Fintype C₀] [DecidableEq C₀]
  {b k j t L : ℕ} {Q s d p : ℝ} {fresh : Bool}
  {P₁ P₂ : Mat (D × D) → Mat B → ℝ} {J : Mat (D × D)}
  {V : I → Matrix C B ℂ} {U : Run D Y}


namespace Single
variable {A : Mat B}

omit [DecidableEq B] in
theorem root (ha : A.PosSemidef) :
    let _ : DecidableEq B := Classical.decEq B
    (CFC.sqrt A)ᴴ * CFC.sqrt A = A := by
  classical
  dsimp only
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self _ ha.nonneg

theorem measurement (hs : 0 ≤ S) (hq : 0 ≤ Q) (ha : A.PosSemidef)
    (hc : (1 - A).PosSemidef) :
    Single b k fresh S Q n (fun (_ : Mat (D × D)) (X : Mat B) => rp A X) := by
  let M : Bool → Mat B := fun i => if i then CFC.sqrt A else CFC.sqrt (1-A)
  let t : Bool → ℝ := fun i => if i then 1 else 0
  have hm : Complete M := by
    simp only [Complete,Fintype.sum_bool,M,ite_true,ite_false,Bool.false_eq_true,root ha,root hc]
    abel
  have ht (i : Bool) : t i ∈ Set.Icc (0:ℝ) 1 := by cases i <;> simp [t]
  have hf := branch (D := D) (k := k) (b := b) (fresh := fresh) (n := n) hs hq hm
    (G := fun i _ X => X.trace.re * t i) (fun i => constant hs hq (ht i))
  refine hf.congr (fun _ _ X => ?_)
  simp only [Fintype.sum_bool,t,M,Bool.false_eq_true,ite_true,ite_false,mul_one,mul_zero,add_zero]
  rw [push,trace_mul_cycle,root ha]
  rfl

theorem inverse (hs : 0 ≤ S) (hq : 0 ≤ Q) (ha : A.PosSemidef)
    (hc : (1 - A).PosSemidef) :
    Single b k fresh S Q n (fun (_ : Mat (D × D)) (X : Mat B) => X.trace.re - rp A X) := by
  refine (measurement hs hq hc (by simpa only [sub_sub_cancel] using ha)).congr
    (fun _ _ X => ?_)
  rw [rp,rp,Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re]

end Single
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
