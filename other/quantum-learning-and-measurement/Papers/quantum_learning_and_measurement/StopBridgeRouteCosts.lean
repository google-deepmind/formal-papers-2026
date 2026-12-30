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

public import Papers.quantum_learning_and_measurement.StopBridgeRouteSpend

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

namespace Loop
variable {M : Loop D H} {root h : H} {x : (M.choice h).X}
  {y : (M.record h x).X} {P : M.State h} {cuts : List ℕ} {b k L : ℕ} {Q : ℝ}

namespace Experiment
open Build
variable {U : Experiment D H} {perfect : Bool} {R₀ : ℝ≥0∞}

variable {l : Limit} {M : Set ℝ}


/-- `misses` is given by `{η | ∃ (H : Type) (U : Experiment D H), U.Respects l ∧ U.Hard n ∧
U.Correct A 1 η}`. -/
def misses (A : Mat (D × D) → Prop) (l : Limit) (n : ℕ) : Set ℝ :=
  {η | ∃ (H : Type) (U : Experiment D H), U.Respects l ∧ U.Hard n ∧ U.Correct A 1 η}

/-- `fixed` is given by `{c : ℝ | ∃ (H : Type) (U : Experiment D H) (n : ℕ) (p : ℝ), U.Respects l
∧ U.Hard n ∧ U.Correct A p η ∧ demand perfect p η ∧ (n:ℝ) ≤ c}`. -/
def fixed (perfect : Bool) (A : Mat (D × D) → Prop) (l : Limit) (η : ℝ) :=
  {c : ℝ | ∃ (H : Type) (U : Experiment D H) (n : ℕ) (p : ℝ),
    U.Respects l ∧ U.Hard n ∧ U.Correct A p η ∧ demand perfect p η ∧ (n:ℝ) ≤ c}

/-- `costs` is given by `{c : ℝ | ∃ (H : Type) (U : Experiment D H) (p r : ℝ), U.Respects l ∧
U.Correct A p η ∧ demand perfect p η ∧ Tendsto U.cost atTop (𝓝 r) ∧ r ≤ c}`. -/
def costs (perfect : Bool) (A : Mat (D × D) → Prop) (l : Limit) (η : ℝ) :=
  {c : ℝ | ∃ (H : Type) (U : Experiment D H) (p r : ℝ),
    U.Respects l ∧ U.Correct A p η ∧ demand perfect p η ∧ Tendsto U.cost atTop (𝓝 r) ∧ r ≤ c}

theorem subset (ha : Physical A') :
    misses A' l n ⊆ Risk.misses A' (l.size D) n (l.room D) := by
  rintro η ⟨H,U,h,hn,hh⟩
  exact h.capped.misses hn ha hh

theorem fixed_subset : fixed perfect A' l η ⊆ costs perfect A' l η := by
  rintro c ⟨H,U,n,p,h,hn,hh,hp,hc⟩
  exact ⟨H,U,p,U.cost n,h,hh,hp,h.capped.fixed_cost hn,(h.capped.cost_le n).trans hc⟩

theorem fixed_of_misses (hm : η ∈ misses A' l n) (hr : allowed perfect η) :
    (n:ℝ) ∈ fixed perfect A' l η := by
  obtain ⟨H,U,h,hn,he⟩ := hm
  exact ⟨H,U,n,1,h,hn,he,hr.complete,le_rfl⟩

theorem expected_lower (hs : Standard A' ε) (ha : Physical A') (hr : allowed perfect η)
    (hc : c ∈ costs perfect A' l η) :
    Resources.cost (dim D) (l.room D) ε * log (1/η) ≤ 6 * Resources.constant * c := by
  obtain ⟨H,U,p,r,h,he,hp,ht,hh⟩ := hc
  exact (h.capped.lower hs ha (hr.reliable hp) he ht).trans (mul_le_mul_of_nonneg_left hh
    (mul_nonneg (by norm_num) Resources.constant_pos.le))

theorem two_lower (hd : Fintype.card D = 2) (he : 1 / 2 < ε) (he' : ε ≤ 1)
    (hr : allowed perfect η) (hc : c ∈ costs perfect (UnitFault D ε) l η) :
    Arc.cost ε η ≤ 363 * c := by
  obtain ⟨H,U,p,r,h,he₁,hp,ht,hh⟩ := hc
  exact (h.capped.exceptional hd he he' (hr.errors hp) he₁ ht).trans
    (mul_le_mul_of_nonneg_left hh (by norm_num))

end Experiment
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
