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

public import Papers.quantum_learning_and_measurement.StopBridgeEveryPrice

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


theorem qubit_possible (hd : Fintype.card D = 2) (he : 0 ≤ ε)
    (hl : 0 < L) (hs : 0 ≤ S) (hq : 0 ≤ Q) (b k n : ℕ) :
    (1-ε^2)^n ∈ prices (UnitFault D ε) b k L S Q n := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  refine ⟨_,bell_plan hl hs hq n,by simp [bell_target],?_⟩
  rintro J ⟨V,hv,rfl⟩
  exact exact_trials hd hv.1 he hv.2 n

theorem qubit_rate (he : 0 ≤ ε) (he' : ε < 1) (n : ℕ) :
    exp (-(n * Arc.rate ε)) = (1-ε^2)^n := by
  have hh : 0 < 1-ε^2 := by nlinarith
  rw [Arc.rate,log_div one_ne_zero hh.ne',Real.log_one,zero_sub,mul_neg,neg_neg,
    Real.exp_natCast_mul,Real.exp_log hh]

theorem every_qubit (hd : Fintype.card D = 2) (he : 1 / 2 < ε) (he' : ε < 1)
    (hl : 0 < L) (hs : 0 ≤ S) (hlo : prices (UnitFault D ε) b k L S 0 n ⊆ M)
    (hhi : M ⊆ Risk.misses (UnitFault D ε) k n S) :
    0 < sInf M ∧ n * Arc.rate ε ≤ -log (sInf M) ∧ -log (sInf M) ≤ 60 * Arc.rate ε * n := by
  have he₀ : 0 ≤ ε := by linarith
  apply sandwich hhi (Risk.special unit_includes hd.ge he he' k n hs)
  rw [qubit_rate he₀ he']
  exact hlo (qubit_possible hd he₀ hl hs le_rfl b k n)

theorem every_perfect (hd : Fintype.card D = 2) (hn : 0 < n)
    (hl : 0 < L) (hs : 0 ≤ S) (hlo : prices (UnitFault D 1) b k L S 0 n ⊆ M)
    (hhi : M ⊆ Risk.misses (UnitFault D 1) k n S) :
    0 ∈ M ∧ sInf M = 0 := by
  have hp := hlo (qubit_possible hd zero_le_one hl hs le_rfl b k n)
  rw [one_pow,sub_self,zero_pow hn.ne'] at hp
  refine ⟨hp,IsLeast.csInf_eq ⟨hp,?_⟩⟩
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card D by omega)
  have hv := shift_qualifies (ε:=1) hd.ge i (show ‖(-1:ℂ)‖ = 1 by simp)
    (by rw [show (-1:ℂ)-1 = -(2:ℂ) by ring,norm_neg,Complex.norm_ofNat,mul_one])
  intro η hη
  obtain ⟨Y,_,U,T,hU,hT,_,hc,_⟩ := hhi hη
  have hJ := hU.valid.law _ (unitary_channel _ hv.1)
  exact (sum_nonneg fun y _ => mul_nonneg (hJ.pos y) (hT y).1).trans (hc _ (unit_includes _ hv))

end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
