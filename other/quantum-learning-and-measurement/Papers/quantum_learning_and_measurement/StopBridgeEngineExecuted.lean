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

public import Papers.quantum_learning_and_measurement.StopBridgeEngineFinite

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

variable {P₀ C₀ : Mat (D × D) → ℝ} {A' : Mat (D × D) → Prop}


theorem controller (h : Finitary D cap S fresh s R₁) : Controller D cap S fresh s R₁ := by
  induction h with
  | finish hs hp => exact .finish hs hp
  | reset hs ha _ ih => exact .reset hs ha ih
  | split hs hv _ ih => exact .split hs hv ih
  | call hn hc hk hw _ ih => exact .call hn hc hk hw ih

theorem controller_nonneg (h : Controller D cap S fresh s R₁) : 0 ≤ s := by
  induction h with
  | finish hs _ => exact hs
  | reset hs _ _ _ => exact hs
  | split hs _ _ _ => exact hs
  | sample hs _ _ _ _ _ _ => exact hs
  | call _ _ _ _ _ ih =>
    exact (show (0:ℝ) ≤ _ from Nat.cast_nonneg _).trans (sub_nonneg.mp ih)

theorem executed (h : Realized cap S n P₀ C₀) : Executed cap S n P₀ C₀ := by
  obtain ⟨R,hr,he⟩ := finite h
  exact ⟨Unit,inferInstance,inferInstance,1,R,unit_col,controller hr,fun J hJ => he J hJ⟩

theorem executed_iff : Executed cap S n P₀ C₀ ↔ Realized cap S n P₀ C₀ := by
  refine ⟨fun h => h.realized ?_,executed⟩
  obtain ⟨_,_,_,_,_,_,hr,_⟩ := h
  exact controller_nonneg hr

theorem achieved_eq (ha : Physical A') (cap n : ℕ) (S : ℝ) :
    Risk.achieved A' cap n S = Risk.misses A' cap n S := by
  ext η
  constructor
  · rintro ⟨P,C,h,hp,hf⟩
    exact (executed_iff.mp h).risk ha hp hf
  rintro ⟨Y,iY,U,T,hU,ht,hp,hf,hn⟩
  have h : Realized cap S n (fun J => accept (U.output J) T) (costOn U) :=
    ⟨Y,iY,U,T,hU,ht,hn,fun _ _ => ⟨rfl,rfl⟩⟩
  exact ⟨_,_,executed h,hp,hf⟩

theorem truncates_iff {H : Stops D} : H.Sequential cap S ↔ H.Truncates cap S :=
  ⟨fun h n => executed_iff.mp (h n),fun h n => executed_iff.mpr (h n)⟩

end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
