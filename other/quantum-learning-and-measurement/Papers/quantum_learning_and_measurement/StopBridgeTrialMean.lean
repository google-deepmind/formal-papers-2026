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

public import Papers.quantum_learning_and_measurement.StopBridgeFlagSeries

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


omit [DecidableEq A] in
theorem average_sub [Nonempty A] (f : A → ℝ) :
    (∑ i, (1-f i)) / dim A = 1 - (∑ i, f i) / dim A := by
  have hd : 0 < dim A := dim_pos
  rw [sum_sub_distrib,sub_div,sum_const,card_univ,nsmul_eq_mul,mul_one,
    show (Fintype.card A : ℝ) = dim A by rfl,div_self hd.ne']

omit [DecidableEq A] in
theorem average_time [Nonempty A] (ht : 0 < t) (f : ℕ → A → ℝ) :
    (∑ j : Fin t, (∑ i, (1 - f j i)) / dim A) / dim (Fin t) =
      1 - (∑ j ∈ range t, ∑ i, f j i) / ((t:ℝ) * dim A) := by
  have h₀ : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
  simp only [average_sub]
  rw [← Finset.sum_div,Fin.sum_univ_eq_sum_range (fun j => ∑ i, f j i)]
  simp [dim]
  ring

/-- `test` is given by `sequence r V i n J (launch i)`. -/
def test (r : Ket D) (V : Matrix D A ℂ) (i : A) (n : ℕ) (J : Mat (D × D)) :=
  sequence r V i n J (launch i)

theorem test_eq (hr : ‖r₀‖ = 1) (hv : V₀ᴴ * V₀ = 1)
    (hk : ∑ i, (K i)ᴴ * K i = 1) (i : A) (n : ℕ) :
    test r₀ V₀ i n (∑ i, choiOp (K i)) = 1 - rejectAt K r₀ V₀ i n := by
  rw [test,sequence,advance_eq,keep]
  change (outputAt K r₀ V₀ i n).trace.re - rejectAt K r₀ V₀ i n = _
  rw [(output_state hk hr hv i n).2,Complex.one_re]

theorem test_average [Nonempty A] (hr : ‖r₀‖ = 1) (hv : V₀ᴴ * V₀ = 1)
    (ht : 0 < t) (hj : Channel J) :
    (∑ j : Fin t, (∑ i, test r₀ V₀ i (j.val+1) J) / dim A) / dim (Fin t) =
      1 - timeMean (blockMatrix J r₀ V₀) t := by
  obtain ⟨K,hk,rfl⟩ := unitAmp_choi_decomposition hj
  simp only [test_eq hr hv hk]
  rw [← time_law hk hr hv]
  exact average_time ht (fun j i => rejectAt K r₀ V₀ i (j+1))

end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
