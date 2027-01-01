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

public import Papers.quantum_learning_and_measurement.StopBridgeCoinMean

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

variable {P R : Mat (D × D) → ℝ}

open Phase.Certification.Finite
variable {A : Type} [Fintype A] [DecidableEq A] {r₀ : Ket D} {V₀ : Matrix D A ℂ}
  {K : I → Mat D} {o : Aux D → Lab A} {ρ : Mat (Lab A)}

variable {A' : Mat (D × D) → Prop} {M : Set ℝ} {v₀ u₀ : ℝ}

variable {perfect : Bool}

namespace Coin
variable {R₀ : Run D X} {T₀ : X → ℝ}


theorem one_call [Nonempty D] (hl : 0 < L) (hs : 0 ≤ S) (hq : 0 ≤ Q) (b k : ℕ) :
    ∃ R : Run D (D × Unit), Schedule D b k L S Q R ∧ ∀ y, R.length y = 1 := by
  obtain ⟨x⟩ := ‹Nonempty D›
  let G := Flow.read D (1 : Mat (D × Unit))
  let F := Flow.next (1 : Mat (D × Unit)) G
  let a : Col (D × Unit) := Matrix.single (x,()) () 1
  have ha : weight a = 1 := by simp [weight_sum,a,Matrix.single_apply,apply_ite (‖·‖),ite_pow]
  refine ⟨Run.start F a,.start ?_ (.call (.inl rfl) .read) ?_ (fun _ => hl) ha,fun _ => rfl⟩
  · exact .call inferInstance (.inl rfl) (by simp [edge]) (by simp)
      (.read (by simpa [edge]) (by simp))
  exact .call inferInstance (.inl rfl) (by simp [edge]) (by simp)
    (.read (by simpa [fee]) (by simp))

theorem pad [Nonempty D] (hl : 0 < L) (hs : 0 ≤ S) (hq : 0 ≤ Q) (b k n : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (R : Run D Y), Schedule D b k L S Q R ∧
      ∀ y, R.length y = n := by
  induction n with
  | zero =>
    obtain ⟨Y,iy,R,_,hR,hn,_⟩ := Plan.idle (D:=D) (b:=b) (k:=k) (L:=L) hs hq
    exact ⟨Y,iy,R,hR,fun y => Nat.eq_zero_of_le_zero (hn y)⟩
  | succ n ih =>
    obtain ⟨Y,iy,R,hR,hn⟩ := ih
    obtain ⟨G,hG,hg⟩ := one_call (D:=D) hl hs hq b k
    exact ⟨Σ _ : Y, D × Unit,inferInstance,R.thenDo (fun _ => G),.join hR (fun _ => hG),
      fun _ => congrArg₂ Nat.add (hn _) (hg _)⟩

theorem pad_plan [Nonempty D] (hl : 0 < L) (hs : 0 ≤ S) (hq : 0 ≤ Q)
    (h : Plan b k L S Q n P) :
    ∃ (Y : Type) (_ : Fintype Y) (U : Run D Y) (T : Y → ℝ),
      Schedule D b k L S Q U ∧ (∀ y, U.length y = n) ∧
      (∀ y, T y ∈ Set.Icc (0:ℝ) 1) ∧ ∀ J, Channel J → accept (U.output J) T = P J := by
  obtain ⟨Y,iy,R,T,hR,hn,ht,hf⟩ := h
  choose Z iz G hG hg using fun y => pad (D:=D) hl hs hq b k (n - R.length y)
  refine ⟨Σ y, Z y,inferInstance,R.thenDo G,fun y => T y.1,.join hR hG,?_,fun _ => ht _,?_⟩
  · rintro ⟨y,z⟩
    exact (congrArg (R.length y + ·) (hg y z)).trans (Nat.add_sub_of_le (hn y))
  intro J hj
  rw [← hf J hj,accept,accept,Fintype.sum_sigma]
  refine sum_congr rfl fun y _ => ?_
  change ∑ z, R.output J y * (G y).output J z * T y = _
  rw [← Finset.sum_mul,← Finset.mul_sum,((hG y).adaptive.valid.law J hj).total,mul_one]

theorem exact_cost (h : Schedule D b k L S Q U) (hn : ∀ y, U.length y = n)
    (hj : Channel J) : costOn U J = n := by
  simp only [costOn,hn,← Finset.sum_mul,(h.adaptive.valid.law _ hj).total,one_mul]

end Coin
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
