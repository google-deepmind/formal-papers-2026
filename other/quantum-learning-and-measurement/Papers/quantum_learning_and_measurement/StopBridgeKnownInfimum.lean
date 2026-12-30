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

public import Papers.quantum_learning_and_measurement.StopBridgeKnownMean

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

variable {M : Set ℝ}

variable {U : Test T H} {R₀ : ℝ≥0∞}


/-- `AnyLimit` is given by `∀ (H : Type) (U : Test T H) p, U.Correct A p η → demand perfect p η →
ENNReal.ofReal v ≤ ENNReal.ofReal a * U.expected`. -/
def AnyLimit (T : Mat D) (perfect : Bool) (A : Mat (D × D) → Prop)
    (η v a : ℝ) :=
  ∀ (H : Type) (U : Test T H) p, U.Correct A p η → demand perfect p η →
    ENNReal.ofReal v ≤ ENNReal.ofReal a * U.expected

theorem AnyLimit.lower {a v : ℝ} (ha : 0 < a) (h : AnyLimit T perfect A η v a)
    (hm : c ∈ average T perfect A η w₀) : v ≤ a * c := by
  obtain ⟨hc,H,U,p,_,hu,hp,he⟩ := hm
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha.le hc)).mp
  rw [ENNReal.ofReal_mul ha.le]
  exact (h H U p hu hp).trans (mul_le_mul_right he _)

theorem AnyLimit.between {a v u z : ℝ} (ha : 0 < a) (h : AnyLimit T perfect A η v a)
    (ho : Optimal T perfect A η v u z)
    (hl : budgets T perfect A η (some 2) ⊆ M)
    (hu : M ⊆ average T perfect A η none) :
    Product.costOrder v a z M := by
  have he := ho.1.1.mono hl
  have hb : BddBelow M := ⟨0,fun _ hc => (hu hc).1⟩
  refine ⟨he,?_,(csInf_le_csInf hb ho.1.1 hl).trans ho.1.2.2⟩
  rw [mul_comm,← div_le_iff₀ ha]
  exact le_csInf he fun c hc => (div_le_iff₀ ha).mpr
    ((h.lower ha (hu hc)).trans_eq (mul_comm _ _))

/-- `FreeOptimal` is given by `Product.costOrder v a z (average T perfect A η (some 2)) ∧
Product.costOrder v a z (average T perfect A η none)`. -/
def FreeOptimal (T : Mat D) (perfect : Bool) (A : Mat (D × D) → Prop)
    (η v a z : ℝ) :=
  Product.costOrder v a z (average T perfect A η (some 2)) ∧
    Product.costOrder v a z (average T perfect A η none)

theorem AnyLimit.optimal {a v u z : ℝ} (ht : Tᴴ * T = 1) (ha : 0 < a)
    (h : AnyLimit T perfect A η v a) (ho : Optimal T perfect A η v u z) :
    FreeOptimal T perfect A η v a z :=
  ⟨h.between ha ho (shorter ht) wider,
    h.between ha ho ((shorter ht).trans wider) (Set.Subset.refl _)⟩

end Known
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
