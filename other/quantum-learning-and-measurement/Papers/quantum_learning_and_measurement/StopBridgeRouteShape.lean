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

public import Papers.quantum_learning_and_measurement.StopBridgeRouteCosts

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




namespace Sequential
variable {f : ℕ → Ledger} {H : Type} {P₀ C₀ : Mat (D × D) → ℝ} {A' : Mat (D × D) → Prop}

namespace Loop
variable {M : Loop D H} {root h : H} {x : (M.choice h).X}
  {y : (M.record h x).X} {P : M.State h} {cuts : List ℕ} {b k L : ℕ} {Q : ℝ}

variable {l : Limit} {U : Experiment D H}


/-- `Uniform` is given by `∀ h x, (M.choice h).good x → M.go h x = true → M.fresh h = true ∨
Fintype.card (M.memory h).X = k+1`. -/
def Uniform (M : Loop D H) (k : ℕ) :=
  ∀ h x, (M.choice h).good x → M.go h x = true →
    M.fresh h = true ∨ Fintype.card (M.memory h).X = k+1

theorem Legal.fresh_credit (l : Legal k S M) (hr : M.credit root ≤ S)
    (hv : M.Live root h) (hf : M.fresh h = true) : M.credit h ≤ S := by
  cases hv with
  | start => exact hr
  | step _ hx hg hy =>
    have hu := l.update _ _ hx hg _ hy
    dsimp only at hu
    rw [ite_eq_left hf] at hu
    exact hu.2

theorem Legal.spend (l : Legal k S M) (hp : M.Stretch h cuts) :
    Loop.spend (level D) cuts ≤ M.credit h := by
  induction hp with
  | nil j => exact l.credit j
  | last hx hg =>
    rw [spend_cons,spend_nil,add_zero,charge_width]
    exact sub_nonneg.mp (l.allowed _ _ hx hg).2.2
  | next hx hg hy he _ ih =>
    have hu := l.update _ _ hx hg _ hy
    dsimp only at hu
    rw [he,ite_eq_right Bool.false_ne_true] at hu
    rw [spend_cons,charge_width]
    exact le_sub_iff_add_le'.mp (ih.trans hu)

theorem Uniform.tail (hu : M.Uniform k) (hl : Legal k S M)
    (hp : M.Stretch h cuts) (hf : M.fresh h = false) :
    cuts = List.replicate cuts.length (k+1) ∧ (cuts ≠ [] → 0 < k) := by
  induction hp with
  | nil => simp
  | @last h x hx hg =>
    have hb := (hu h x hx hg).resolve_left (by simp [hf])
    have hc := (hl.allowed h x hx hg).1.resolve_left (by simp [hf])
    simp [width,hf,hb]
    omega
  | @next h x y cuts hx hg hy he _ ih =>
    have hb := (hu h x hx hg).resolve_left (by simp [hf])
    have hc := (hl.allowed h x hx hg).1.resolve_left (by simp [hf])
    rw [List.length_cons,List.replicate_succ]
    have hw : M.width h = k+1 := by simp [width,hf,hb]
    exact ⟨congrArg₂ List.cons hw (ih he).1,fun _ => by omega⟩

theorem Uniform.shape (hu : M.Uniform k) (hl : Legal k S M)
    (hp : M.Stretch h cuts) (hf : M.fresh h = true) :
    cuts = [] ∨ ∃ j, cuts = 1 :: List.replicate j (k+1) ∧ (0 < j → 0 < k) := by
  cases hp with
  | nil => exact .inl rfl
  | last => exact .inr ⟨0,by simp [width,hf],by simp⟩
  | @next h x y cuts hx hg hy he hp =>
    obtain ⟨ht,hk⟩ := hu.tail hl hp he
    exact .inr ⟨cuts.length,congrArg₂ List.cons (by simp [width,hf]) ht,
      fun hj => hk (List.ne_nil_of_length_pos hj)⟩

end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
