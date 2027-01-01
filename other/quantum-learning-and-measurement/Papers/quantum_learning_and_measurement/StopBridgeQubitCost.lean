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

public import Papers.quantum_learning_and_measurement.StopBridgeOptimalHard
public import Papers.quantum_learning_and_measurement.CertFiniteConfidence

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


theorem allowed.errors (hr : allowed perfect η) (hp : demand perfect p η) : Arc.errors p η := by
  cases perfect with
  | true => exact Or.inl ⟨hp,hr.1,hr.2⟩
  | false => exact Or.inr ⟨hp,hr.1,hr.2⟩

theorem qubit_cost_lower (hd : Fintype.card D = 2) (he : 1 / 2 < ε) (he' : ε ≤ 1)
    (hr : allowed perfect η) (hc : c ∈ costs perfect (UnitFault D ε) b k L S Q η) :
    Arc.cost ε η ≤ 363 * c := by
  obtain ⟨Y,_,U,T,hU,ht,hp,h,hc⟩ := hc
  exact (hU.adaptive.unitary_special unit_includes ht hd.ge he he' (hr.errors hp) h).trans
    (mul_le_mul_of_nonneg_left hc (by norm_num))

theorem qubit_cost_upper (hd : Fintype.card D = 2) (he : 1 / 2 < ε) (he' : ε ≤ 1)
    (hr : allowed perfect η) (hl : 0 < L) (hs : 0 ≤ S) (hq : 0 ≤ Q) (b k : ℕ) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Arc.cost ε η ∧ η ∈ prices (UnitFault D ε) b k L S Q n := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  rcases he'.eq_or_lt with rfl | he'
  · refine ⟨1,by decide,by rw [Arc.endpoint,Nat.cast_one],_,bell_plan hl hs hq 1,
      by simp [bell_target],?_⟩
    rintro J ⟨V,hv,rfl⟩
    rw [pow_one,zero_error hd hv.1 hv.2]
    exact hr.1.le
  obtain ⟨n,hn,hm,hf⟩ := uniform_qubit hd (by linarith : 0 < ε) he' hr.1
    (hr.half.trans_lt (by norm_num))
  refine ⟨n,hn,hm,_,bell_plan hl hs hq n,by simp [bell_target],?_⟩
  rintro J ⟨V,hv,rfl⟩
  exact hf V hv.1 hv.2

theorem qubit_band (hd : Fintype.card D = 2) (he : 1 / 2 < ε) (he' : ε ≤ 1)
    (hr : allowed perfect η) (hl : 0 < L) (hs : 0 ≤ S) (hq : 0 ≤ Q)
    (harder : hard perfect (UnitFault D ε) b k L S Q η ⊆ M)
    (easier : M ⊆ costs perfect (UnitFault D ε) b k L S Q η) :
    M.Nonempty ∧ Arc.cost ε η ≤ 363 * sInf M ∧ sInf M ≤ Arc.cost ε η := by
  obtain ⟨n,_,hn,h⟩ := qubit_cost_upper hd he he' hr hl hs hq b k
  have hp := harder (hard_le h hr)
  have hh : ∀ x ∈ M, Arc.cost ε η / 363 ≤ x :=
    fun x hx => (div_le_iff₀' (by norm_num : (0:ℝ) < 363)).mpr
      (qubit_cost_lower hd he he' hr (easier hx))
  exact ⟨⟨n,hp⟩,(div_le_iff₀' (by norm_num : (0:ℝ) < 363)).mp
    (le_csInf ⟨_,hp⟩ hh),(csInf_le ⟨_,fun _ => hh _⟩ hp).trans hn⟩

end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
