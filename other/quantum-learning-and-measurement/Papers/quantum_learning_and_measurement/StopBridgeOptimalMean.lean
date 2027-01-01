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

public import Papers.quantum_learning_and_measurement.StopBridgeLevelCost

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


/-- `costBand` is given by `M.Nonempty ∧ v ≤ 6 * Resources.constant * sInf M ∧ sInf M ≤ 1752195 *
v`. -/
def costBand (v : ℝ) (M : Set ℝ) :=
  M.Nonempty ∧ v ≤ 6 * Resources.constant * sInf M ∧ sInf M ≤ 1752195 * v

theorem costBand.of_bounds (hi : ∃ c ∈ M, c ≤ 1752195 * v₀)
    (hl : ∀ c ∈ M, v₀ ≤ 6 * Resources.constant * c) : costBand v₀ M := by
  obtain ⟨c,hc,h⟩ := hi
  have hp : 0 < 6 * Resources.constant := mul_pos (by norm_num) Resources.constant_pos
  have hh := (le_csInf (s:=M) ⟨c,hc⟩ fun x hx => (div_le_iff₀' hp).mpr (hl x hx))
  exact ⟨⟨c,hc⟩,(div_le_iff₀' hp).mp hh,
    (csInf_le ⟨_,fun x hx => (div_le_iff₀' hp).mpr (hl x hx)⟩ hc).trans h⟩

/-- `meanLevels` is given by `{c | ∃ Q, c ∈ costs perfect A b k L S Q η}`. -/
def meanLevels (perfect : Bool) (A : Mat (D × D) → Prop) (b k L : ℕ) (S η : ℝ) :=
  {c | ∃ Q, c ∈ costs perfect A b k L S Q η}

/-- `meanBits` is given by `{c | ∃ S, c ∈ costs perfect A b k L S Q η}`. -/
def meanBits (perfect : Bool) (A : Mat (D × D) → Prop) (b k L : ℕ) (Q η : ℝ) :=
  {c | ∃ S, c ∈ costs perfect A b k L S Q η}

theorem lower_mean (hs : Standard A' ε) (hr : allowed perfect η)
    (hc : c ∈ meanLevels perfect A' b k L S η) :
    Resources.cost (dim D) S ε * log (1/η) ≤ 6 * Resources.constant * c := by
  obtain ⟨Q,Y,_,U,T,hU,ht,hp,h,hc⟩ := hc
  exact (hU.adaptive.confidence hs ht (hr.reliable hp) h).trans
    (mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num) Resources.constant_pos.le))

theorem lower_bits (hs : Standard A' ε) (hr : allowed perfect η) (hk : 0 < k)
    (hc : c ∈ meanBits perfect A' b k L Q η) :
    Resources.cost (dim D) (total k L Q) ε * log (1/η) ≤ 6 * Resources.constant * c := by
  obtain ⟨S,Y,_,U,T,hU,ht,hp,h,hc⟩ := hc
  exact ((hU.policy.adaptive hk).confidence hs ht (hr.reliable hp) h).trans
    (mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num) Resources.constant_pos.le))

theorem optimal_mean (hs : Standard A' ε) (ha : ∀ J, A' J → ChannelFault D ε J)
    (hl : 0 < L) (hk : k ≤ Fintype.card D) (hb : k + 1 ≤ b)
    (hS : 0 ≤ S) (hL : S ≤ ((L - 1 : ℕ) : ℝ) * k) (hr : allowed perfect η) :
    costBand (Resources.cost (dim D) S ε * log (1/η)) (meanLevels perfect A' b k L S η) := by
  refine costBand.of_bounds ?_ (fun _ => lower_mean hs hr)
  obtain ⟨n,_,hn,Q,h⟩ := possible hs ha hl hk hb hS hL hr.1 hr.half
  exact ⟨n,⟨Q,mean_le (fun J hj => (ha J hj).1) h hr⟩,hn⟩

theorem optimal_bits (hs : Standard A' ε) (ha : ∀ J, A' J → ChannelFault D ε J)
    (hl : 0 < L) (hk : k ≤ Fintype.card D) (hb : k + 1 ≤ b)
    (hk₀ : 0 < k) (hq : 0 ≤ Q) (hr : allowed perfect η) :
    costBand (Resources.cost (dim D) (total k L Q) ε * log (1/η))
      (meanBits perfect A' b k L Q η) := by
  refine costBand.of_bounds ?_ (fun _ => lower_bits hs hr hk₀)
  obtain ⟨n,_,hn,h⟩ := possible_bits hs ha hl hk hb hk₀ hq hr.1 hr.half
  exact ⟨n,⟨_,mean_le (fun J hj => (ha J hj).1) h hr⟩,hn⟩

end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
