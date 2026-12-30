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

public import Papers.quantum_learning_and_measurement.StopBridgeCampaignExtended
public import Papers.quantum_learning_and_measurement.CertFiniteLifetime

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


/-- Width in the companion construction. -/
inductive Width (D : Type) [Fintype D] (b : ℕ) :
    {B Y : Type} → [Fintype B] → Bool → Flow D B Y → Prop
  | read {B Y : Type} [Fintype B] {M : Matrix Y B ℂ} {f : Bool} :
      Width D b f (Flow.read D M)
  | branch {B I : Type} [Fintype B] {L Y : I → Type}
      [∀ i, Fintype (L i)] {V : ∀ i, Matrix (L i) B ℂ}
      {G : ∀ i, Flow D (L i) (Y i)} {f : Bool}
      (hg : ∀ i, Width D b f (G i)) :
      Width D b f (Flow.branch V G)
  | call {B E Y : Type} [Fintype B] [Fintype E] [DecidableEq E]
      {W : Matrix (D × E) B ℂ} {G : Flow D (D × E) Y} {f : Bool}
      (hb : f = true ∨ Fintype.card B ≤ b) (hg : Width D b false G) :
      Width D b f (Flow.next W G)

omit [DecidableEq B] [DecidableEq D] [Fintype Y] in
theorem Width.mono (h : Width D b fresh F) (hb : b ≤ k) : Width D k fresh F := by
  induction h with
  | read => exact .read
  | branch _ ih => exact .branch ih
  | call he _ ih => exact .call (he.imp_right fun hp => hp.trans hb) ih

theorem raise_bits (h : Paid D k fresh Q F) (hh : Q ≤ d) :
    Paid D k fresh d F := by
  induction h generalizing d with
  | read hs hm => exact .read (hs.trans hh) hm
  | branch hs hv _ ih => exact .branch (hs.trans hh) hv (fun i => ih i hh)
  | call hn hc hk hw _ ih => exact .call hn hc hk hw (ih (sub_le_sub hh le_rfl))

/-- `Single` in the companion construction. -/
def Single (b k : ℕ) (fresh : Bool) (S Q : ℝ) (n : ℕ)
    (P : Mat (D × D) → Mat B → ℝ) :=
  ∃ (Y : Type) (_ : Fintype Y) (F : Flow D B Y) (T : Y → ℝ),
    Tree D k fresh S F ∧ Width D b fresh F ∧ Paid D k fresh Q F ∧
    (∀ y, F.length y ≤ n) ∧ (∀ y, T y ∈ Set.Icc (0:ℝ) 1) ∧
    ∀ J, Channel J → ∀ X, accept (F.output J X) T = P J X

theorem Single.raise (h : Single b k fresh S Q n P₁) (hb : b ≤ j) (hs : S ≤ s)
    (hq : Q ≤ d) (hn : n ≤ m) : Single j k fresh s d m P₁ := by
  obtain ⟨Y,iy,F,T,hf,hw,hq',hl,ht,he⟩ := h
  exact ⟨Y,iy,F,T,hf.mono hs,hw.mono hb,raise_bits hq' hq,fun y => (hl y).trans hn,ht,he⟩

theorem Single.congr (h : Single b k fresh S Q n P₁)
    (he : ∀ J, Channel J → ∀ X, P₁ J X = P₂ J X) : Single b k fresh S Q n P₂ := by
  obtain ⟨Y,iy,F,T,hf,hw,hq,hl,ht,ha⟩ := h
  exact ⟨Y,iy,F,T,hf,hw,hq,hl,ht,fun J hj X => (ha J hj X).trans (he J hj X)⟩

end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
