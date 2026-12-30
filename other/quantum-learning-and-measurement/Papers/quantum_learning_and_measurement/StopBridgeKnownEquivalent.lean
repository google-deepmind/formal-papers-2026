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

public import Papers.quantum_learning_and_measurement.StopBridgeKnownClasses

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

open Phase.Certification.Finite
variable {T₁ V₁ : Mat D} {T₂ : Mat B} {K₁ : Fin n → Mat (D × D)}

namespace Known
variable {T V W : Mat D} {A B : Mat (D × D) → Prop} {l : Limit} {perfect : Bool}

open Build
variable {w₀ : Option ℕ}


/-- `family` in the companion construction. -/
def family (D : Type) [Fintype D] [DecidableEq D] : Option ℕ → Experiment.Family D
  | none => Experiment.all D
  | some b => Experiment.Path.registers D b

theorem fits_iff (U : Test (1 : Mat D) H) :
    U.Fits w₀ ↔ family D w₀ H (experiment U) := by
  cases w₀ with
  | none => exact ⟨fun _ => trivial,fun _ _ h => nomatch h⟩
  | some b =>
    refine ⟨fun h => h b rfl,?_⟩
    rintro h j hj
    cases hj
    exact h

namespace Pair
variable (h₀ : Pair T A B)
include h₀

theorem miss_eq (l : Limit) (n : ℕ) :
    misses T A l n = Experiment.Path.misses B l n := by
  refine Set.Subset.antisymm (h₀.backward.miss_le.trans ?_) (Set.Subset.trans ?_ h₀.forward.miss_le)
  · rintro η ⟨H,U,hu,he,hh⟩
    exact ⟨H,experiment U,hu,he,hh⟩
  rintro η ⟨H,U,hu,he,hh⟩
  exact ⟨H,identity U,hu,he,hh⟩

theorem fixed_eq (perfect : Bool) (l : Limit) (η : ℝ) :
    fixed T perfect A l η = Experiment.Path.fixed perfect B l η := by
  refine Set.Subset.antisymm (h₀.backward.fixed_le.trans ?_) (Set.Subset.trans ?_
      h₀.forward.fixed_le)
  · rintro c ⟨H,U,n,p,hu,he,hh,hp,hc⟩
    exact ⟨H,experiment U,n,p,hu,he,hh,hp,hc⟩
  rintro c ⟨H,U,n,p,hu,he,hh,hp,hc⟩
  exact ⟨H,identity U,n,p,hu,he,hh,hp,hc⟩

theorem costs_eq (perfect : Bool) (l : Limit) (η : ℝ) :
    costs T perfect A l η = Experiment.Path.costs perfect B l η := by
  refine Set.Subset.antisymm (h₀.backward.costs_le.trans ?_) (Set.Subset.trans ?_
      h₀.forward.costs_le)
  · rintro c ⟨H,U,p,r,hu,he,hp,hh,hc⟩
    exact ⟨H,experiment U,p,r,hu,he,hp,hh,hc⟩
  rintro c ⟨H,U,p,r,hu,he,hp,hh,hc⟩
  exact ⟨H,identity U,p,r,hu,he,hp,hh,hc⟩

theorem budgets_eq (perfect : Bool) (η : ℝ) (w : Option ℕ) :
    budgets T perfect A η w = Experiment.Path.budgets perfect B η (family D w) := by
  refine Set.Subset.antisymm (h₀.backward.budgets_le.trans ?_)
    (Set.Subset.trans ?_ h₀.forward.budgets_le)
  · rintro c ⟨H,U,n,p,hu,he,hh,hp,hc⟩
    exact ⟨H,experiment U,n,p,(fits_iff U).mp hu,he,hh,hp,hc⟩
  rintro c ⟨H,U,n,p,hu,he,hh,hp,hc⟩
  exact ⟨H,identity U,n,p,(fits_iff (identity U)).mpr hu,he,hh,hp,hc⟩

theorem errors_eq (n : ℕ) (w : Option ℕ) :
    errors T A n w = Experiment.Path.errors B n (family D w) := by
  refine Set.Subset.antisymm (h₀.backward.errors_le.trans ?_)
    (Set.Subset.trans ?_ h₀.forward.errors_le)
  · rintro η ⟨H,U,hu,he,hh⟩
    exact ⟨H,experiment U,(fits_iff U).mp hu,he,hh⟩
  rintro η ⟨H,U,hu,he,hh⟩
  exact ⟨H,identity U,(fits_iff (identity U)).mpr hu,he,hh⟩

end Pair
end Known
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
