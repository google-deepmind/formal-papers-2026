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

public import Papers.quantum_learning_and_measurement.StopBridgeProductConfidence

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

namespace Product
open QuantumLearning.StopBridge
variable {J : Mat (D × D)} {X₀ : Mat B} {G₀ : Mat C} {D₀ E₀ : Type}
  {W₀ : Matrix C B ℂ} {u₀ : Col B} {R : ℕ → Mat (D × D)}

variable {B' Y' : I → Type} [∀ i, Fintype (B' i)] [∀ i, DecidableEq (B' i)]
  [∀ i, Fintype (Y' i)] {R' : ∀ i, Matrix (B' i) B ℂ} {G' : ∀ i, Flow D (B' i) (Y' i)}
  {F' : Flow D (D × E) Y} {M' : Matrix Y B ℂ}

variable {P P₀ : Mat (D × D) → ℝ} {A' : Mat (D × D) → Prop}



variable {perfect : Bool} {M : Set ℝ} {F₀ : Bool → Mat (Slots n D)}


theorem universal_register [Nonempty D] (ha : Physical A') :
    Weak.broad A' ⊆ budgets true A' (Weak.miss (dim D)) := by
  rintro x ⟨n,b,L,S,_,_,_,⟨Q,P,hP,hp,h⟩,hn⟩
  obtain ⟨H,hH,he⟩ := plan hP
  exact ⟨n,H,hH,(he _ (unitary_channel _ (by simp))).trans hp,
    fun J hj => (he _ (ha _ hj)).trans_le (h _ hj),hn⟩

theorem weak (hs : Standard A' ε) (ha : ∀ J, A' J → ChannelFault D ε J) :
    Weak.range ε (12*π) (budgets true A' (Weak.miss (dim D))) := by
  have hd := hs.size
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  apply Weak.range_of (by positivity) hs.range hs.upper
  · obtain ⟨Q,P,hP,hp,h⟩ := Weak.unrestricted ha hs.range hs.upper
    obtain ⟨H,hH,he⟩ := plan hP
    exact ⟨_,H,hH,(he _ (unitary_channel _ (by simp))).trans hp,
      fun J hj => (he _ (ha J hj).1).trans_le (h _ hj),le_rfl⟩
  rintro x ⟨n,H,hH,hp,h,hn⟩
  have hr := Weak.in_range (dim_pos (n:=D))
  have hh := joint_first hs hH h hr.1 hr.2.le hp
  have h₀ := dim_pos (n:=D)
  rw [Weak.confidence,show dim D/ε * (1/dim D) = 1/ε by field_simp] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hn (by positivity))

open Asymptotics

theorem weak_limit {ι : Type} {l : Filter ι} {e : ι → ℝ}
    (D : ι → Type) [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]
    (he : Tendsto e l (𝓝[>] 0)) (hd : Tendsto (fun x => dim (D x) * (e x) ^ 2) l atTop) :
    let joint := fun x => sInf (budgets true (ChannelFault (D x) (e x)) (Weak.miss (dim (D x))))
    let qubit := fun x => sInf (Weak.small (ChannelFault (D x) (e x)))
    joint =Θ[l] (fun x => 1/e x) ∧ qubit =Θ[l] (fun x => 1/(e x)^2) ∧ joint =o[l] qubit := by
  obtain ⟨ht,hp⟩ := tendsto_nhdsWithin_iff.mp he
  have h₀ : ∀ᶠ x in l, 0 < e x := hp
  have h₁ : ∀ᶠ x in l, Weak.range (e x) (12*π)
      (budgets true (ChannelFault (D x) (e x)) (Weak.miss (dim (D x)))) := by
    filter_upwards [h₀,ht.eventually_le_const zero_lt_one,Filter.tendsto_atTop.mp hd 2]
      with x hx hu hg
    have hd' : 2 ≤ dim (D x) := hg.trans (mul_le_of_le_one_right
      (show 0 ≤ dim (D x) by unfold dim;positivity) (by nlinarith))
    unfold dim at hd'
    exact weak (Standard.channels (by exact_mod_cast hd') hx hu) (fun _ h => h)
  have hJ := Weak.range_theta (by positivity) h₀ h₁
  have hQ := (Weak.asymptotics D he hd).2.1
  exact ⟨hJ,hQ,(hJ.trans_isLittleO (Weak.reciprocal he)).trans_isTheta hQ.symm⟩

end Product
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
