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

public import Papers.quantum_learning_and_measurement.StopBridgeWeakOrder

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

namespace Weak

open Asymptotics
variable {ι : Type} {l : Filter ι} {e : ι → ℝ} {z : ι → Set ℝ}


theorem range_theta (hp : 0 < c) (he : ∀ᶠ x in l, 0 < e x)
    (h : ∀ᶠ x in l, range (e x) c (z x)) :
    (fun x => sInf (z x)) =Θ[l] (fun x => 1/e x) := by
  have hv : ∀ᶠ x in l, 0 < sInf (z x) := by
    filter_upwards [he,h] with x he' h'
    exact pos_of_mul_pos_right ((by positivity : (0:ℝ) < 1/e x).trans_le h'.2.1) hp.le
  constructor
  · apply IsBigO.of_bound 1752194
    filter_upwards [he,h,hv] with x he' h' hv'
    rw [Real.norm_of_nonneg hv'.le,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1/e x),
      ← mul_div_assoc,mul_one]
    exact h'.2.2
  apply IsBigO.of_bound c
  filter_upwards [he,h,hv] with x he' h' hv'
  rw [Real.norm_of_nonneg hv'.le,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1/e x)]
  exact h'.2.1

theorem reciprocal (he : Tendsto e l (𝓝[>] 0)) :
    (fun x => 1/e x) =o[l] (fun x => 1/(e x)^2) := by
  obtain ⟨ht,hp⟩ := tendsto_nhdsWithin_iff.mp he
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [hp,ht.eventually_le_const hc] with x hp' hh
  have he' : 0 < e x := hp'
  rw [Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1 / e x),
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1 / (e x)^2),← mul_div_assoc,
    mul_one,div_le_div_iff₀ he' (sq_pos_of_pos he'),one_mul,pow_two]
  exact mul_le_mul_of_nonneg_right hh he'.le

theorem asymptotics (D : ι → Type) [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]
    (he : Tendsto e l (𝓝[>] 0)) (hd : Tendsto (fun x => dim (D x) * (e x) ^ 2) l atTop) :
    (fun x => sInf (broad (ChannelFault (D x) (e x)))) =Θ[l] (fun x => 1/e x) ∧
    (fun x => sInf (small (ChannelFault (D x) (e x)))) =Θ[l] (fun x => 1/(e x)^2) ∧
    (fun x => sInf (broad (ChannelFault (D x) (e x)))) =o[l]
      (fun x => sInf (small (ChannelFault (D x) (e x)))) := by
  obtain ⟨ht,hp⟩ := tendsto_nhdsWithin_iff.mp he
  have he₀ : ∀ᶠ x in l, 0 < e x := hp
  have hh : ∀ᶠ x in l,
      range (e x) Resources.constant (broad (ChannelFault (D x) (e x))) ∧
      range ((e x)^2) (2*Resources.constant) (small (ChannelFault (D x) (e x))) := by
    filter_upwards [he₀,ht.eventually_le_const zero_lt_one,Filter.tendsto_atTop.mp hd 2]
      with x he' hu h
    have hd' : 2 ≤ dim (D x) := h.trans (mul_le_of_le_one_right
      (show 0 ≤ dim (D x) by unfold dim;positivity) (by nlinarith))
    unfold dim at hd'
    apply distinction (by exact_mod_cast hd') he' hu
    exact (div_le_iff₀ (sq_pos_of_pos he')).mpr (by linarith only [h])
  have h₁ := range_theta Resources.constant_pos he₀ (hh.mono fun _ h => h.1)
  have h₂ := range_theta (mul_pos (by norm_num) Resources.constant_pos)
    (he₀.mono fun _ h => sq_pos_of_pos h) (hh.mono fun _ h => h.2)
  exact ⟨h₁,h₂,(h₁.trans_isLittleO (reciprocal he)).trans_isTheta h₂.symm⟩

end Weak
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
