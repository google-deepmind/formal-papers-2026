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

public import Papers.quantum_learning_and_measurement.StopBridgeRouteCalls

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


open Loop
theorem Closed.campaign (h : Closed cap S n (System.target P₀ C₀)) :
    ∃ (H : Type) (U : Campaign D H cap S), U.loop.Uniform cap ∧ U.Hard n ∧
      ∀ J, Channel J → U.stream.book J n true = (P₀ J,C₀ J) := by
  obtain ⟨M,g,hm₀,hM,hg,he⟩ := h
  let N := M.attach g
  let Q := project (1:Col Unit)
  have hh (m : ℕ) (hm : n ≤ m) (J : Mat (D × D)) (hj : Channel J) :
      done (N.process.logbook none Q J) m = 1 := by
    change (N.eval m none Q J true).1 + (N.eval m none Q J false).1 = 1
    have h₁ : (N.eval m none Q J true).1 = P₀ J := congrArg Prod.fst (he m hm J hj true)
    have h₂ : (N.eval m none Q J false).1 = 1-P₀ J := congrArg Prod.fst (he m hm J hj false)
    rw [h₁,h₂,add_sub_cancel]
  have ht : Tendsto (done (N.process.logbook none Q (choiOp 1))) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' <| (eventually_ge_atTop n).mono fun m hm =>
      (hh m hm _ (unitary_channel 1 (by simp))).symm
  let U : Campaign D N.H cap S :=
    ⟨N.process,Machine.Graph.legal (hM.attach hg),N.measured,none,rfl,le_rfl,Q,
      Finite.outer_pos _,show Q.trace = 1 by simp [Q,project],ht⟩
  exact ⟨N.H,U,(hm₀.attach (g:=g) Gate.blank_pinned).uniform,hh n le_rfl,fun J hj =>
      he n le_rfl J hj true⟩

theorem Closed.implement (h : Closed (l.size D) (l.room D) n (System.target P₀ C₀))
    (hv : l.Valid) (ha : Physical A') (ht : P₀ (choiOp 1) = p)
    (hf : ∀ J, A' J → P₀ J ≤ η) :
    ∃ (H : Type) (U : Experiment D H), U.Respects l ∧ U.Hard n ∧ U.Correct A' p η ∧
      Tendsto U.cost atTop (𝓝 (C₀ (choiOp 1))) := by
  obtain ⟨H,U,hu,hn,he⟩ := h.campaign
  have h₀ := he _ (unitary_channel (1:Mat D) (by simp))
  have hs : U.cost n = C₀ (choiOp 1) := congrArg Prod.snd h₀
  refine ⟨H,U.raw,hu.respects hv U,hn,U.raw_correct ((hn.correct_iff ha).mpr ⟨?_,?_⟩),?_⟩
  · exact (congrArg Prod.fst h₀).trans ht
  · exact fun J hj => (congrArg Prod.fst (he J (ha J hj))).trans_le (hf J hj)
  exact hs ▸ hn.cost

theorem Closed.misses (h : Closed (l.size D) (l.room D) n (System.target P₀ C₀))
    (hv : l.Valid) (ha : Physical A') (ht : P₀ (choiOp 1) = 1)
    (hf : ∀ J, A' J → P₀ J ≤ η) : η ∈ Experiment.misses A' l n := by
  obtain ⟨H,U,hu,hn,he,_⟩ := h.implement hv ha ht hf
  exact ⟨H,U,hu,hn,he⟩

end Rigid
end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
