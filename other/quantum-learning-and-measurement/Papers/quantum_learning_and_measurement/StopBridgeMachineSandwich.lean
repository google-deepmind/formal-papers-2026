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

public import Papers.quantum_learning_and_measurement.StopBridgeMachineCosts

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

namespace Loop.Campaign
open Engine
variable {U : Campaign D H cap S}

open Build
variable {b k L : ℕ} {Q : ℝ} {perfect : Bool} {M : Set ℝ}


theorem expected_lower (hs : Standard A' ε) (ha : Physical A') (hr : allowed perfect η)
    (hc : c ∈ costs perfect A' cap S η) :
    Resources.cost (dim D) S ε * log (1/η) ≤ 6 * Resources.constant * c := by
  obtain ⟨H,U,p,r,h,he,ht,hh⟩ := hc
  have hm := U.lower hs ha (hr.reliable he) h ht
  rw [show 32400 * exp 1 = 6 * Resources.constant by rw [Resources.constant];ring] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left hh
    (mul_nonneg (by norm_num) Resources.constant_pos.le))

theorem adaptive_subset [Nonempty D] (ha : Physical A') :
    Build.costs perfect A' b k L S Q η ⊆ costs perfect A' k S η := by
  rintro c ⟨Y,iY,G,T,hG,ht,hp,hr,hc⟩
  let n := univ.sup G.length
  have hn : ∀ y, G.length y ≤ n := fun y => le_sup (f:=G.length) (mem_univ y)
  obtain ⟨H,U,_,h,he,hf⟩ := of_adaptive ha hG.adaptive ht hp hr hn
  exact ⟨H,U,_,_,h,he,hf,hc⟩

theorem direct_subset [Nonempty D] (ha : Physical A') :
    Build.hard perfect A' b k L S Q η ⊆ fixed perfect A' k S η := by
  rintro c ⟨n,P,⟨Y,iY,G,T,hG,hn,ht,hf⟩,hp,hr,hc⟩
  have hh : accept G.target T = P (choiOp 1) := hf _ (unitary_channel _ (by simp))
  obtain ⟨H,U,h,he,hp',_⟩ := of_adaptive ha hG.adaptive ht (hh ▸ hp)
    (fun J hj => (hf J (ha J hj)).trans_le (hr J hj)) hn
  exact ⟨H,U,n,_,h,he,hp',hc⟩

theorem cost_between (hs : Standard A' ε) (ha : ∀ J, A' J → ChannelFault D ε J)
    (hl : 0 < L) (hk : k ≤ Fintype.card D) (hb : k + 1 ≤ b)
    (hS : 0 ≤ S) (hL : S ≤ ((L - 1 : ℕ) : ℝ) * k) (hr : allowed perfect η)
    (hlo : hardLevels perfect A' b k L S η ⊆ M)
    (hhi : M ⊆ costs perfect A' k S η) :
    costBand (Resources.cost (dim D) S ε * log (1/η)) M := by
  refine costBand.of_bounds ?_ (fun _ hx => expected_lower hs (fun J hj => (ha J hj).1) hr (hhi hx))
  obtain ⟨n,_,hn,Q,h⟩ := possible hs ha hl hk hb hS hL hr.1 hr.half
  exact ⟨n,hlo ⟨Q,hard_le h hr⟩,hn⟩

end Loop.Campaign
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
