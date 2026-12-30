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

public import Papers.quantum_learning_and_measurement.StopBridgeEngineRows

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


/-- `FiniteValue` is given by `∃ R : Reply D Unit n, Finitary D cap S true S R ∧ ∀ J, Channel J →
R (project 1) (fun _ => J) = v J true`. -/
def FiniteValue (cap : ℕ) (S : ℝ) (n : ℕ) (v : Value D) :=
  ∃ R : Reply D Unit n, Finitary D cap S true S R ∧
    ∀ J, Channel J → R (project 1) (fun _ => J) = v J true

/-- `FiniteBlock` is given by `∃ R : Reply D B n, Finitary D cap S fresh s R ∧ ∀ P J, Channel J →
R P (fun _ => J) = v P J true`. -/
def FiniteBlock (cap : ℕ) (S : ℝ) (fresh : Bool) (s : ℝ) (n : ℕ) (v : Response D B) :=
  ∃ R : Reply D B n, Finitary D cap S fresh s R ∧
    ∀ P J, Channel J → R P (fun _ => J) = v P J true

theorem unit_col : weight (1:Col Unit) = 1 := by simp [weight,pair]

theorem finite_read (hs : 0 ≤ s) (hm : M'ᴴ * M' = 1) (hv : ∀ y, FiniteValue cap S n (v₀ y)) :
    FiniteBlock cap S fresh s n (read M' v₀) := by
  unfold FiniteValue at hv
  choose R hR he using hv
  let G : Y → Reply D Unit n := fun y => Reply.reset 1 (R y)
  refine ⟨Reply.split (rows M') G,.split hs (rows_complete hm)
    (fun y => .reset hs unit_col (hR y)),?_⟩
  intro P J hJ
  unfold read Reply.split
  refine sum_congr rfl fun y _ => ?_
  dsimp only [G,Reply.reset]
  rw [trace_row,he y J hJ]

theorem finite_branch (hs : 0 ≤ s) (hV : Complete V) {v : ∀ i, Response D (L' i)}
    (hv : ∀ i, FiniteBlock cap S fresh s n (v i)) :
    FiniteBlock cap S fresh s n (branch V v) := by
  unfold FiniteBlock at hv
  choose R hR he using hv
  exact ⟨_,.split hs hV hR,fun P J hJ => sum_congr rfl fun i _ => he i _ J hJ⟩

theorem finite_call (hn : Nonempty (D × E)) (hc : fresh = true ∨ 2 ≤ Fintype.card B)
    (hk : edge B D fresh ≤ cap) (hw : Wᴴ * W = 1) {v : Response D (D × E)}
    (hg : FiniteBlock cap S false (s - edge B D fresh) n v) :
    FiniteBlock cap S fresh s (n+1) (query W v) := by
  obtain ⟨R,hR,he⟩ := hg
  refine ⟨_,.call hn hc hk hw hR,fun P J hJ => ?_⟩
  change R (send J (push W P)) (fun _ => J) + P.trace.re • ((0,1):ℝ × ℝ) = _
  rw [he _ _ hJ,query,tick,Nat.cast_one]

/-- `finiteSystem` in the companion construction. -/
def finiteSystem (D : Type) [Fintype D] [DecidableEq D] (cap : ℕ) (S : ℝ) : System D cap S where
  completeSet n := {v | FiniteValue cap S n v}
  openBlocks f s n := {v | FiniteBlock cap S f s n v}
  close hs hp := ⟨_,.finish hs hp,fun J _ => by
    simp [Reply.finish,Finite.outer_trace,unit_col,close,Sequential.reward]⟩
  same h he := by
    obtain ⟨R,hr,hR⟩ := h
    exact ⟨R,hr,fun J hj => (hR J hj).trans (he J hj true)⟩
  congr h he := by
    obtain ⟨R,hr,hR⟩ := h
    exact ⟨R,hr,fun P J hj => (hR P J hj).trans (he P J hj true)⟩
  beginBlock hs ha h := by
    obtain ⟨R,hr,hR⟩ := h
    exact ⟨_,.reset hs ha hr,fun J hj => by
      simp [Reply.reset,Finite.outer_trace,unit_col,hR _ J hj]⟩
  vacant hs _ := ⟨_,.finish hs (Set.left_mem_Icc.mpr zero_le_one),
    fun P J _ => by simp [Reply.finish]⟩
  read := finite_read
  branch hs hv hg := finite_branch hs hv hg
  call _ hn hc hk _ hw hg := finite_call hn hc hk hw hg

theorem finite {P'₀ C'₀ : Mat (D × D) → ℝ} (h : Realized cap S n (D := D) P'₀ C'₀) :
    FiniteValue cap S n (System.target P'₀ C'₀) :=
  (finiteSystem D cap S).realized h

end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
