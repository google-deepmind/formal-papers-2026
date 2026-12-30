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

public import Papers.quantum_learning_and_measurement.StopBridgePreparation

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

open Operation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {good : Ω → Prop}
  {C₀ I₀ : Ω → Type} [∀ x, Fintype (C₀ x)] [∀ x, DecidableEq (C₀ x)] [∀ x, Fintype (I₀ x)]
  {N₀ : ∀ x, I₀ x → Matrix (C₀ x) B ℂ} {G₀ : ∀ x, Reply D (C₀ x) n}


namespace Prepare

/-- `before` is given by `root M`. -/
def before (M : I → Matrix C B ℂ) (_ : Unit) := root M

omit [DecidableEq C] in
theorem before_effect (M : I → Matrix C B ℂ) : effect (before M) = effect M := by
  simp [effect,before,root_gram]

omit [DecidableEq C] in
theorem before_pass (M : I → Matrix C B ℂ) (P : Mat B) :
    pass (before M) P = push (root M) P := by simp [pass,before]

omit [∀ x, DecidableEq (C₀ x)] [MeasurableSpace Ω] in
theorem Works.choose (hs : 0 ≤ s) (h : ∀ x, good x → Works cap S fresh s (N₀ x) (G₀ x)) :
    ∃ U : Ω → Reply D B n, (∀ x, Finitary D cap S fresh s (U x)) ∧
      ∀ x, good x → ∀ P, P.PosSemidef → ∀ K, (∀ i, Channel (K i)) →
        U x (pass (before (N₀ x)) P) K = G₀ x (pass (N₀ x) P) K := by
  classical
  have hh (x : Ω) : ∃ U : Reply D B n, Finitary D cap S fresh s U ∧
      (good x → ∀ P, P.PosSemidef → ∀ K, (∀ i, Channel (K i)) →
        U (pass (before (N₀ x)) P) K = G₀ x (pass (N₀ x) P) K) := by
    by_cases hx : good x
    · obtain ⟨U,hu,he⟩ := h x hx
      exact ⟨U,hu,fun _ P hp K hk => by rw [before_pass];exact he _ hp K hk⟩
    · exact ⟨_,.finish hs (Set.left_mem_Icc.mpr zero_le_one),fun hh => (hx hh).elim⟩
  choose U hu he using hh
  exact ⟨U,hu,he⟩

omit [∀ x, DecidableEq (C₀ x)] in
theorem Works.average [IsFiniteMeasure μ] (hs : 0 ≤ s) (hm : Reply.Recorded μ N₀ G₀)
    (hg : ∀ᵐ x ∂μ, good x) (hi : Integrable (fun x => effect (N₀ x)) μ)
    (he : (∫ x, effect (N₀ x) ∂μ) = 1)
    (hf : ∀ x, good x → Works cap S fresh s (N₀ x) (G₀ x)) :
    Reduced cap S fresh s (Reply.average μ N₀ G₀) := by
  obtain ⟨U,hU,hA⟩ := Works.choose hs hf
  let M := fun x => before (N₀ x)
  have ha (P : Mat B) (hp : P.PosSemidef) (K : Fin n → Mat (D × D)) (hk : ∀ i, Channel (K i)) :
      (fun x => U x (pass (M x) P) K) =ᵐ[μ] fun x => G₀ x (pass (N₀ x) P) K :=
    hg.mono fun x hx => hA x hx P hp K hk
  have hm' : Reply.Recorded μ M U :=
    fun P hp K hk => (hm _ hp _ hk).congr (ha P hp K hk).symm
  have hi' : Integrable (fun x => effect (M x)) μ := by simpa only [M,before_effect]
  have he' : (∫ x, effect (M x) ∂μ) = 1 := by simpa only [M,before_effect]
  obtain ⟨R,hr,hh⟩ := Reduced.average hs hm' hg hi' he' (cap := cap) (S := S) (fresh := fresh)
    (fun x _ => ⟨_,hU x,fun _ _ _ _ => rfl⟩)
  exact ⟨R,hr,fun P hp K hk => (integral_congr_ae (ha _ hp _ hk).symm).trans (hh _ hp _ hk)⟩

end Prepare
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
