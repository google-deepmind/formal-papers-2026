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

public import Papers.quantum_learning_and_measurement.StopBridgeRouteCover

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


/-- Fields of `Route` for the companion construction: `core`, `measured`, `cap`. -/
structure Route (M : Loop D H) (root : H) (k : ℕ) (S : ℝ) : Prop where
  /-- `Route.core` has type `M.Core`. -/
  core : M.Core
  /-- `Route.measured` has type `M.Measured`. -/
  measured : M.Measured
  /-- `Route.cap` has type `M.Cap root k S`. -/
  cap : M.Cap root k S

/-- `Supported` is given by `∀ h s, M.Stage root k S h s → Reduced k S (M.clear h) s (R h)`. -/
def Supported (M : Loop D H) (root : H) (k : ℕ) (S : ℝ) (R : M.Strategy n) :=
  ∀ h s, M.Stage root k S h s → Reduced k S (M.clear h) s (R h)

namespace Route

variable (l : M.Route root k S)
include l

theorem propagate {R : M.Strategy n} (hr : M.Supported root k S R)
    (hs : M.Stage root k S h s) (hx : (M.choice h).good x) (hg : M.go h x = true)
    (y : (M.record h x).X) (hy : (M.record h x).good y) :
    Reduced k S false (s-M.fee h) (R (M.step h x y)) := by
  have hn := hs.next l.cap hx hg hy
  have hh := hr _ _ hn
  by_cases hc : M.clear (M.step h x y) = true
  · rw [hc] at hh
    exact (hh.mono hn.credit).one_level (l.core.clear_next hx hg hy hc)
      (hs.cover.permits hx hg).2
  have hf : ¬ M.fresh (M.step h x y) = true := fun h₀ => hc (clear_fresh h₀)
  rw [Bool.eq_false_iff.mpr hc,ite_eq_right hf] at hh
  exact hh

theorem observes (b : Bool) (hr : M.Supported root k S (M.truncated b n))
    (hs : M.Stage root k S h s) (hx : (M.choice h).good x) (hg : M.go h x = true) :
    Reduced k S false (s-M.fee h) (M.observe (M.truncated b n) h x) :=
  (l.core.after h x hx hg).keep (hs.cover.permits hx hg).2 (l.measured.after b n h x hx hg)
    (l.propagate hr hs hx hg)

theorem initial (b : Bool) (hs : M.Stage root k S h s) (hx : (M.choice h).good x) :
    Prepare.Works k S (M.clear h) s ((M.before h).factors x) (M.initial b h x) := by
  refine .finish hs.cover.nonneg ?_ _
  split
  · exact Set.left_mem_Icc.mpr zero_le_one
  exact reward_valid (l.core.reward _ _ hx (Bool.eq_false_iff.mpr (by assumption))) _

theorem action_succ (b : Bool) (hr : M.Supported root k S (M.truncated b n))
    (hs : M.Stage root k S h s) (hx : (M.choice h).good x) :
    Prepare.Works k S (M.clear h) s ((M.before h).factors x) (M.action b (n+1) h x) := by
  rw [action,choose]
  split <;> rename_i hg
  · have hB := (l.core.ready _ _ hx hg).1
    exact .call _ (l.core.ready _ _ hx hg).2 (l.core.clear_allowed hx hg)
      (by rw [clear_fee]; exact (hs.cover.permits hx hg).1)
      (by rw [clear_fee]; exact l.observes b hr hs hx hg)
  exact .finish hs.cover.nonneg
    (reward_valid (l.core.reward _ _ hx (Bool.eq_false_iff.mpr hg)) _) _

end Route
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
