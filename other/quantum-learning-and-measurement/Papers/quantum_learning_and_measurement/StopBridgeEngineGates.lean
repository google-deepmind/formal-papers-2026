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

public import Papers.quantum_learning_and_measurement.StopBridgeEngineValues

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
open Sampling
variable {fresh : Bool} {s : ℝ} {J : Mat (D × D)} {P : Mat B}
  {A : Matrix C B ℂ} {M : I → Matrix C B ℂ} {L' : I → Type}
  [∀ i, Fintype (L' i)] [∀ i, DecidableEq (L' i)]

variable {R₁ R₂ : Reply D B n} {p : ℝ} {a : Col C}
  {K : Fin n → Mat (D × D)}
  {V : ∀ i, Matrix (L' i) B ℂ} {G' : ∀ i, Reply D (L' i) n}



namespace Engine
variable {fresh : Bool} {s : ℝ} {F' : Flow D (D × E) Y}
  {Y' : I → Type} [∀ i, Fintype (Y' i)] {P' : ∀ i, Flow D (L' i) (Y' i)}
  {M' : Matrix Y B ℂ} {u₀ : Col B} {G₀ : ∀ y, Run D (Z y)}

variable {v₀ : Y → Value D} {v₁ v₂ : Value D} {P₁ P₂ : Response D B}


/-- `read` is given by `fun P J b => ∑ y, (push M P y y).re • v y J b`. -/
def read (M : Matrix Y B ℂ) (v : Y → Value D) : Response D B :=
  fun P J b => ∑ y, (push M P y y).re • v y J b

/-- `branch` is given by `fun P J b => ∑ i, v i (push (V i) P) J b`. -/
def branch (V : ∀ i, Matrix (L' i) B ℂ) (v : ∀ i, Response D (L' i)) : Response D B :=
  fun P J b => ∑ i, v i (push (V i) P) J b

/-- `query` is given by `fun P J b => v (send J (push W P)) J b + P.trace.re • tick 1`. -/
def query (W : Matrix (D × E) B ℂ) (v : Response D (D × E)) : Response D B :=
  fun P J b => v (send J (push W P)) J b + P.trace.re • tick 1

omit [DecidableEq D] [Fintype D] [DecidableEq B] in
theorem follow_read (M : Matrix Y B ℂ) (v : Y → Value D) :
    follow (Flow.read D M) v = read M v := by
  funext P J b
  simp only [follow,Flow.read,show tick 0 = 0 by simp [tick],add_zero,read]

omit [DecidableEq D] [Fintype D] [DecidableEq B] [∀ i, Fintype (L' i)]
  [∀ i, DecidableEq (L' i)] in
theorem follow_branch (V : ∀ i, Matrix (L' i) B ℂ) (G : ∀ i, Flow D (L' i) (Y' i))
    (v : (Σ i, Y' i) → Value D) :
    follow (Flow.branch V G) v = branch V (fun i => follow (G i) (fun y => v ⟨i,y⟩)) := by
  funext P J b
  exact Fintype.sum_sigma _

theorem follow_query (W : Matrix (D × E) B ℂ) (hw : Wᴴ * W = 1) (hf : F'.Valid)
    (v : Y → Value D) (P : Mat B) (hj : Channel J) (b : Bool) :
    follow (Flow.next W F') v P J b = query W (follow F' v) P J b := by
  simp only [follow,Flow.next,tick_add,query,← add_assoc]
  conv_lhs =>
    enter [2,y]
    rw [smul_add]
  rw [sum_add_distrib,← Finset.sum_smul,hf.trace _ hj,send_trace hj,push_trace hw]

omit [DecidableEq C] in
omit [Fintype B] in
theorem nonempty [Finite B] (hn : Nonempty B) (hw : Aᴴ * A = 1) : Nonempty C := by
  let _ := Fintype.ofFinite B
  have hh := (rank_mul_le_right Aᴴ A).trans A.rank_le_card_height
  rw [hw,Matrix.rank_one] at hh
  exact Fintype.card_pos_iff.mp ((Fintype.card_pos_iff.mpr hn).trans_le hh)

theorem follow_empty (hn : IsEmpty B) (ht : Tree D cap fresh s F) (v : Y → Value D) :
    follow F v = 0 := by
  funext P J b
  have h : P = 0 := Subsingleton.elim _ _
  have h₀ (y : Y) : F.output J 0 y = 0 := (Build.point_linear ht J y).map_zero
  simp [follow,h,h₀]

end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
