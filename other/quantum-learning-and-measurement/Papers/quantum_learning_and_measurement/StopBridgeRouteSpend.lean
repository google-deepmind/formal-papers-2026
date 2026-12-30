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

public import Papers.quantum_learning_and_measurement.StopBridgeRouteLimit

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

variable {l : Limit} {U : Experiment D H}


omit [DecidableEq D] in
theorem spend_limit (hp : ∀ i ∈ cuts, Bits.levels (Fintype.card D) i ≤ k) :
    spend (level D) cuts ≤ cuts.length * (k:ℝ) := by
  have hh := (cuts.map (level D)).sum_le_length_nsmul (k:ℝ) (by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    exact Nat.cast_le.mpr (hp i hi))
  simpa only [spend,List.length_map,nsmul_eq_mul] using hh

omit [DecidableEq D] in
theorem spend_bits (hp : ∀ i ∈ cuts, Bits.levels (Fintype.card D) i ≤ k)
    (hq : spend Bits.bits cuts ≤ Q) :
    spend (level D) cuts ≤ Bits.budget k Q := by
  by_cases hk : 0 < k
  · induction cuts generalizing Q with
    | nil => exact Bits.budget_nonneg k hq
    | cons i ps ih =>
      have ht := Bits.one hk (hp i List.mem_cons_self)
      rw [spend_cons] at hq ⊢
      have hu := ih (Q:=Q-Bits.bits i) (fun j hj => hp j (List.mem_cons_of_mem _ hj))
        (le_sub_iff_add_le'.mpr hq)
      rw [Bits.split_budget] at hu
      exact le_trans (add_le_add_left ht _) (le_sub_iff_add_le'.mp hu)
  have he : k = 0 := by omega
  exact (spend_limit hp).trans (by simp [he,Bits.budget])

omit [DecidableEq D] in
theorem Limit.Fits.duration (ha : l.Fits D cuts) (hf : cuts = [] ∨ ∃ rest, cuts = 1 :: rest) :
    spend (level D) cuts ≤ ((l.lifetime-1:ℕ):ℝ) * l.size D := by
  rcases hf with rfl|⟨ps,rfl⟩
  · rw [spend_nil];positivity
  have hl := ha.1
  rw [List.length_cons] at hl
  have hp : ps.length ≤ l.lifetime-1 := by omega
  rw [spend_cons,show level D 1 = 0 by simp [level,Bits.levels],zero_add]
  exact (spend_limit (fun j hj => ha.limit j (List.mem_cons_of_mem _ hj))).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) (Nat.cast_nonneg _))

omit [DecidableEq D] in
theorem Limit.Fits.room (ha : l.Fits D cuts) (hf : cuts = [] ∨ ∃ rest, cuts = 1 :: rest) :
    spend (level D) cuts ≤ l.room D := by
  have hh := ha.2.2
  rw [Limit.charge] at hh
  rw [Limit.room]
  split <;> rename_i hlog
  · rw [Bits.total_eq]
    rw [ite_eq_left hlog] at hh
    exact le_min (spend_bits ha.limit hh) (ha.duration hf)
  rw [ite_eq_right hlog] at hh
  exact le_min hh (ha.duration hf)

theorem Experiment.Respects.capped (h : U.Respects l) : U.Capped (l.size D) (l.room D) := by
  intro j hj hf p hp
  have hu := h j hj hf p hp
  exact ⟨hu.room (hp.fresh_first hf),hu.limit⟩

end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
