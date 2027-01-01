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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedLifetime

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

open Operation

open QuantumLearning.Reset.Reuse

namespace Sequential
namespace Instruments

variable {I : Type} {B : Register} {C : I → Register}

open Engine Engine.Machine Loop Loop.Known Build Phase.Certification.Finite Transfer Board
namespace Price
variable {A B : Mat (D × D) → Prop} {P₀ C₀ : Mat (D × D) → ℝ}
  {l : Limit} {T : Mat D} {k b : ℕ} {perfect : Bool} {M : Set ℝ} {w₀ : Option ℕ}

theorem qubit_possible (ht : Tᴴ * T = 1) (hv : l.Valid) (hd : Fintype.card D = 2)
    (he : 0 ≤ ε) (n : ℕ) :
    (1-ε^2)^n ∈ misses T (gates T ε) l n := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  refine (all_unitaries ht ε).realize hv (Rigid.bell_plan (hv.nonneg D) n)
    (by simp [bell_target]) ?_
  rintro J ⟨V,hv,rfl⟩
  exact exact_trials hd hv.1 he hv.2 n

theorem short_rate (ht : Tᴴ * T = 1) (hv : l.Valid) (hd : Fintype.card D = 2)
    (he : 1 / 2 < ε) (he' : ε < 1) (n : ℕ) :
    Sharp n ε (misses T (gates T ε) l n) := by
  have he₀ : 0 ≤ ε := by linarith
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  apply Build.sandwich ((all_unitaries ht ε).error.trans (Experiment.subset physical_gates))
    (Risk.special unit_includes hd.ge he he' (l.size D) n (hv.nonneg D))
  rw [Build.qubit_rate he₀ he']
  exact qubit_possible ht hv hd he₀ n

theorem endpoint (ht : Tᴴ * T = 1) (hv : l.Valid) (hd : Fintype.card D = 2) (hn : 0 < n) :
    Known.Exact (misses T (gates T 1) l n) := by
  have hp := qubit_possible ht hv hd zero_le_one n
  rw [one_pow,sub_self,zero_pow hn.ne'] at hp
  refine ⟨hp,IsLeast.csInf_eq ⟨hp,?_⟩⟩
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card D by omega)
  have hu := shift_qualifies (ε:=1) hd.ge i (show ‖(-1:ℂ)‖ = 1 by simp)
    (by rw [show (-1:ℂ)-1 = -(2:ℂ) by ring,norm_neg,Complex.norm_ofNat,mul_one])
  intro η hη
  obtain ⟨Y,_,G,T',hG,hT,_,hc,_⟩ :=
    Experiment.subset physical_gates ((all_unitaries ht 1).error hη)
  have hJ := hG.valid.law _ (unitary_channel _ hu.1)
  exact (sum_nonneg fun y _ => mul_nonneg (hJ.pos y) (hT y).1).trans (hc _ (unit_includes _ hu))

end Price
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
