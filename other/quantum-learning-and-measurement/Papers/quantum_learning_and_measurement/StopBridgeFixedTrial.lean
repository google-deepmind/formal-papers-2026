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

public import Papers.quantum_learning_and_measurement.StopBridgeFixedRead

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


namespace Single
theorem mix (hs : 0 ≤ S) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h₁ : ∑ i, w i = 1) {G : I → Mat (D × D) → Mat B → ℝ}
    (hg : ∀ i, Single k fresh S n (G i)) :
    Single k fresh S n (fun J X => ∑ i, w i * G i J X) := by
  let M := fun i => √(w i) • (1:Mat B)
  have hm : Complete M := by
    simp only [Complete,M,conjTranspose_smul,conjTranspose_one,star_trivial,
      Matrix.smul_mul,Matrix.one_mul,smul_smul,Real.mul_self_sqrt (hw _),← Finset.sum_smul,
      h₁,one_smul]
  refine (branch hs hm hg).congr (fun J hj X => ?_)
  refine sum_congr rfl fun i _ => ?_
  rw [show M i = √(w i) • (1:Mat B) from rfl,
    Operation.weighted_push _ _ (hw i),show push (1:Mat B) X = X by simp [push]]
  exact ((hg i).linear hj).map_smul _ _

theorem uniform [Nonempty I] (hs : 0 ≤ S)
    {G : I → Mat (D × D) → Mat B → ℝ} (hg : ∀ i, Single k fresh S n (G i)) :
    Single k fresh S n (fun J X => (∑ i, G i J X) / dim I) := by
  have hd : 0 < dim I := by unfold dim;positivity
  let w : I → ℝ := fun _ => (dim I)⁻¹
  have h₁ : ∑ i, w i = 1 := by
    simp only [w,sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ hd.ne'
  refine (mix hs (fun _ => (inv_pos.mpr hd).le) h₁ hg).congr (fun J _ X => ?_)
  rw [← Finset.mul_sum,div_eq_mul_inv,mul_comm]

theorem prepare (hs : 0 ≤ S) {X : Mat B}
    (hp : X.PosSemidef) (ht : X.trace = 1) (hf : Single k fresh S n P₁) :
    Single k fresh S n (fun J (A : Mat Unit) => P₁ J (Operation.pass (Prepare.columns X) A)) :=
  through hs (Prepare.columns_complete hp ht) hf

end Single

/-- `Trial` is given by `∃ φ : Mat (D × D) → Mat Unit → ℝ, Single k true S n φ ∧ ∀ J, Channel J →
φ J (project (1:Col Unit)) = P J`. -/
def Trial (k : ℕ) (S : ℝ) (n : ℕ) (P : Mat (D × D) → ℝ) :=
  ∃ φ : Mat (D × D) → Mat Unit → ℝ, Single k true S n φ ∧
    ∀ J, Channel J → φ J (project (1:Col Unit)) = P J

theorem Single.trial (hs : 0 ≤ S) {X : Mat B}
    (hp : X.PosSemidef) (ht : X.trace = 1) (h : Single k true S n P₁)
    (he : ∀ J, Channel J → P₁ J X = P J) : Trial k S n P := by
  refine ⟨_,Single.prepare hs hp ht h,fun J hj => ?_⟩
  rw [Prepare.ensemble hp,he _ hj]

namespace Trial

theorem uniform [Nonempty I] (hs : 0 ≤ S)
    {G : I → Mat (D × D) → ℝ} (hg : ∀ i, Trial k S n (G i)) :
    Trial k S n (fun J => (∑ i, G i J) / dim I) := by
  unfold Trial at hg
  choose φ hφ he using hg
  refine ⟨_,Single.uniform hs hφ,fun J hj => ?_⟩
  dsimp only
  simp only [he _ J hj]

theorem congr (h : Trial k S n P) (he : ∀ J, Channel J → P J = R J) :
    Trial k S n R := by
  obtain ⟨φ,hφ,h₀⟩ := h
  exact ⟨φ,hφ,fun J hj => (h₀ J hj).trans (he J hj)⟩

end Trial
end Rigid
end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
