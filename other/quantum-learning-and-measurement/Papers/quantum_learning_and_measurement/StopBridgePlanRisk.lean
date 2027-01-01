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

public import Papers.quantum_learning_and_measurement.StopBridgeCompile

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


/-- `prices` is given by `{η | ∃ P, Plan b k L S Q n P ∧ P (choiOp 1) = 1 ∧ ∀ J, A J → P J ≤ η}`.
-/
def prices (A : Mat (D × D) → Prop) (b k L : ℕ) (S Q : ℝ) (n : ℕ) :=
  {η | ∃ P, Plan b k L S Q n P ∧ P (choiOp 1) = 1 ∧ ∀ J, A J → P J ≤ η}

/-- `levels` is given by `{η | ∃ Q, η ∈ prices A b k L S Q n}`. -/
def levels (A : Mat (D × D) → Prop) (b k L : ℕ) (S : ℝ) (n : ℕ) :=
  {η | ∃ Q, η ∈ prices A b k L S Q n}

theorem subset (ha : Physical A') : levels A' b k L S n ⊆ Risk.misses A' k n S := by
  rintro η ⟨Q,P,hp,he,h⟩
  obtain ⟨_,hf⟩ := hp.realized
  exact hf.risk ha he h

theorem subset_bits (hk : 0 < k) (ha : Physical A') :
    prices A' b k L S Q n ⊆ Risk.misses A' k n (total k L Q) := by
  rintro η ⟨P,⟨Y,iy,U,T,hu,hn,ht,hf⟩,he,h⟩
  exact ⟨Y,iy,U,T,hu.policy.adaptive hk,ht,
    (hf _ (unitary_channel _ (by simp))).trans he,
    fun J hj => (hf J (ha J hj)).trans_le (h J hj),hn⟩

theorem sandwich (hf : M ⊆ Risk.misses A' k n S)
    (hb : 0 < Risk.optimum A' k n S ∧ -log (Risk.optimum A' k n S) ≤ u₀)
    (he : exp (-v₀) ∈ M) :
    0 < sInf M ∧ v₀ ≤ -log (sInf M) ∧ -log (sInf M) ≤ u₀ := by
  obtain ⟨hp,hq⟩ := Risk.among ⟨_,he⟩ (fun _ h => hf h) hb.1
  have hm : BddBelow M := by
    by_contra hn
    exact hp.ne' (Real.sInf_of_not_bddBelow hn)
  have h := log_le_log hp (csInf_le hm he)
  rw [Real.log_exp] at h
  exact ⟨hp,by linarith only [h],hq.trans hb.2⟩

theorem unit_fault (J : Mat (D × D)) (h : UnitFault D ε J) : ChannelFault D ε J := by
  obtain ⟨V,hv,rfl⟩ := h
  exact ⟨unitary_channel _ hv.1,hv.2⟩

theorem achievability [Nonempty D] (ha : ∀ J, A' J → ChannelFault D ε J)
    (hp : Performance D n L k S ε v₀) (hb : k + 1 ≤ b) :
    exp (-v₀) ∈ levels A' b k L S n := by
  obtain ⟨P,hP,he,hh⟩ := hp
  exact ⟨_,P,(compile hP).raise hb le_rfl le_rfl le_rfl le_rfl,he,
    fun J hj => hh _ (ha J hj).1 (ha J hj).2⟩

end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
