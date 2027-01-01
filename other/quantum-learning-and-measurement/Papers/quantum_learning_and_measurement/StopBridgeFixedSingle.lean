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

public import Papers.quantum_learning_and_measurement.StopBridgeFixedResponse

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

open Matrix UnitaryMemory
open QuantumLearning.CombFactor hiding Register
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

variable {P₀ C₀ : Mat (D × D) → ℝ} {A' : Mat (D × D) → Prop}

namespace Machine
open Sequential
variable {X₁ : Type} [Fintype X₁] {B₁ : Register} {C₁ : X₁ → Register}
  {V₁ : ∀ x : X₁, Matrix (C₁ x).X B₁.X ℂ}

variable {H₀ H₁ : Type} {r₁ : Meter} {slots₀ : H₀ → Meter} {g₁ : Gate D H₀ r₁ slots₀}
  {M₀ : Graph D} {h₀ : M₀.H} {V₀ : Value D}


variable {U : Deck D B} {U₁ : Deck D (D × E)} {U₂ : ∀ i, Deck D (L' i)}
  {v₃ : ∀ i, Response D (L' i)} {P₃ : Response D (D × E)}
variable {k t : ℕ} {l : Loop.Limit} {G₁ : X₁ → Graph D}

namespace Rigid

variable {P₁ P₂ : Mat (D × D) → Mat B → ℝ} {V : I → Matrix C B ℂ}
  {P R : Mat (D × D) → ℝ} {U : Run D Y}


/-- `Single` is given by `∃ (Y : Type) (_ : Fintype Y) (F : Flow D B Y) (T : Y → ℝ), Fixed D k
fresh S F ∧ (∀ y, F.length y ≤ n) ∧ (∀ y, T y ∈ Set.Icc (0:ℝ) 1) ∧ ∀ J, Channel J → ∀ X, accept
(F.output J X) T = P J X`. -/
def Single (k : ℕ) (fresh : Bool) (S : ℝ) (n : ℕ) (P : Mat (D × D) → Mat B → ℝ) :=
  ∃ (Y : Type) (_ : Fintype Y) (F : Flow D B Y) (T : Y → ℝ),
    Fixed D k fresh S F ∧ (∀ y, F.length y ≤ n) ∧
    (∀ y, T y ∈ Set.Icc (0:ℝ) 1) ∧ ∀ J, Channel J → ∀ X, accept (F.output J X) T = P J X

namespace Single

theorem raise (h : Single k fresh S n P₁) (hs : S ≤ s) (hn : n ≤ m) :
    Single k fresh s m P₁ := by
  obtain ⟨Y,iy,F,T,hf,hl,ht,he⟩ := h
  exact ⟨Y,iy,F,T,hf.mono hs,fun y => (hl y).trans hn,ht,he⟩

theorem congr (h : Single k fresh S n P₁)
    (he : ∀ J, Channel J → ∀ X, P₁ J X = P₂ J X) : Single k fresh S n P₂ := by
  obtain ⟨Y,iy,F,T,hf,hl,ht,ha⟩ := h
  exact ⟨Y,iy,F,T,hf,hl,ht,fun J hj X => (ha J hj X).trans (he J hj X)⟩

theorem constant (hs : 0 ≤ S) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Single k fresh S n (fun (_ : Mat (D × D)) (X : Mat B) => X.trace.re * p) := by
  let F := Flow.read D (1:Mat B)
  have hf : Fixed D k fresh S F := .read hs (by simp)
  refine ⟨B,inferInstance,F,fun _ => p,hf,fun _ => Nat.zero_le _,fun _ => hp,?_⟩
  intro J hj X
  rw [accept,← Finset.sum_mul,hf.tree.valid.trace J hj]

theorem branch (hs : 0 ≤ S) (hv : Complete V)
    {G : I → Mat (D × D) → Mat C → ℝ} (hg : ∀ i, Single k fresh S n (G i)) :
    Single k fresh S n (fun J X => ∑ i, G i J (push (V i) X)) := by
  unfold Single at hg
  choose Y iy F T hf hl ht he using hg
  refine ⟨Σ i, Y i,inferInstance,Flow.branch V F,fun y => T y.1 y.2,.branch hs hv hf,
    fun y => hl y.1 y.2,fun y => ht y.1 y.2,?_⟩
  intro J hj X
  rw [accept,Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => he i J hj (push (V i) X)

theorem call (hn : Nonempty (D × E)) (hc : fresh = true ∨ 2 ≤ Fintype.card B)
    (hb : fresh = true ∨ Fintype.card B = k + 1) (hk : edge B D fresh ≤ k) (hw : Wᴴ * W = 1)
    {G : Mat (D × D) → Mat (D × E) → ℝ} (hg : Single k false (S - edge B D fresh) n G) :
    Single k fresh S (n+1) (fun J X => G J (send J (push W X))) := by
  obtain ⟨Y,iy,F,T,hf,hl,hv,he⟩ := hg
  exact ⟨Y,iy,Flow.next W F,T,.call (hf.tree.nonempty hn) hc hk hb hw hf,
    fun y => Nat.succ_le_succ (hl y),hv,fun J hj X => he J hj (send J (push W X))⟩

end Single
end Rigid
end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
