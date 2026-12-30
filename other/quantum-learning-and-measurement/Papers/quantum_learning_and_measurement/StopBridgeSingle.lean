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

public import Papers.quantum_learning_and_measurement.StopBridgeWidth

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

theorem constant (hs : 0 ≤ S) (hq : 0 ≤ Q) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Single b k fresh S Q n (fun (_ : Mat (D × D)) (X : Mat B) => X.trace.re * p) := by
  let F := Flow.read D (1:Mat B)
  have hf : Tree D k fresh S F := .read hs (by simp)
  refine ⟨B,inferInstance,F,fun _ => p,hf,.read,.read hq (by simp),fun _ => Nat.zero_le _,
    fun _ => hp,?_⟩
  intro J hj X
  rw [accept,← Finset.sum_mul,hf.valid.trace J hj]

theorem branch (hs : 0 ≤ S) (hq : 0 ≤ Q) (hv : Complete V)
    {G : I → Mat (D × D) → Mat C → ℝ}
    (hg : ∀ i, Single b k fresh S Q n (G i)) :
    Single b k fresh S Q n (fun J X => ∑ i, G i J (push (V i) X)) := by
  unfold Single at hg
  choose Y iy F T hf hw hp hl ht he using hg
  refine ⟨Σ i, Y i,inferInstance,Flow.branch V F,fun y => T y.1 y.2,.branch hs hv hf,
    .branch hw,.branch hq hv hp,fun y => hl y.1 y.2,fun y => ht y.1 y.2,?_⟩
  intro J hj X
  rw [accept,Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => he i J hj (push (V i) X)

theorem call (hn : Nonempty (D × E)) (hc : fresh = true ∨ 2 ≤ Fintype.card B)
    (hb : fresh = true ∨ Fintype.card B ≤ b) (hk : edge B D fresh ≤ k) (hw : Wᴴ * W = 1)
    {G : Mat (D × D) → Mat (D × E) → ℝ}
    (hg : Single b k false (S - edge B D fresh) (Q - fee B fresh) n G) :
    Single b k fresh S Q (n+1) (fun J X => G J (send J (push W X))) := by
  obtain ⟨Y,iy,F,T,hf,ht,hq,hl,hv,he⟩ := hg
  exact ⟨Y,iy,Flow.next W F,T,.call (hf.nonempty hn) hc hk hw hf,.call hb ht,
    .call (hf.nonempty hn) hc hk hw hq,fun y => Nat.succ_le_succ (hl y),hv,
    fun J hj X => he J hj (send J (push W X))⟩

end Single
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
