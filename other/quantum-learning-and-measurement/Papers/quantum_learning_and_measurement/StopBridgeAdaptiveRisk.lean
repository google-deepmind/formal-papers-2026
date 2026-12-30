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

public import Papers.quantum_learning_and_measurement.StopBridgeAdaptiveBudget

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
variable {A' : Mat (D × D) → Prop} {p : ℝ}

namespace Risk

/-- `misses` is given by `{η : ℝ | ∃ (Y : Type) (_ : Fintype Y) (L : Run D Y) (T : Y → ℝ),
Adaptive D cap S L ∧ (∀ y, T y ∈ Set.Icc (0:ℝ) 1) ∧ accept L.target T = 1 ∧ Responds L T A η ∧ ∀
y, L.length y ≤ n}`. -/
def misses (A : Mat (D × D) → Prop) (cap n : ℕ) (S : ℝ) :=
  {η : ℝ | ∃ (Y : Type) (_ : Fintype Y) (L : Run D Y) (T : Y → ℝ),
    Adaptive D cap S L ∧ (∀ y, T y ∈ Set.Icc (0:ℝ) 1) ∧ accept L.target T = 1 ∧
      Responds L T A η ∧ ∀ y, L.length y ≤ n}

/-- `optimum` is given by `sInf (misses A cap n S)`. -/
def optimum (A : Mat (D × D) → Prop) (cap n : ℕ) (S : ℝ) := sInf (misses A cap n S)

theorem one_possible (A : Mat (D × D) → Prop) (cap n : ℕ) (hs : 0 ≤ S) :
    1 ∈ misses A cap n S := by
  let F := Flow.read D (1:Mat Unit)
  let a : Col Unit := 1
  have ha : weight a = 1 := by simp [a,weight_sum]
  have ht : Adaptive D cap S (Run.start F a) := .start (.read hs (by simp)) ha
  have he (J : Mat (D × D)) : accept ((Run.start F a).output J) (fun _ => 1) = 1 := by
    simp [accept,Run.start,F,Flow.read,push,a,project]
  exact ⟨Unit,inferInstance,_,fun _ => 1,ht,fun _ => ⟨zero_le_one,le_rfl⟩,he _,
    fun J _ => (he J).le,fun _ => Nat.zero_le n⟩

theorem bound (hs : Standard A' ε) (cap n : ℕ) (hS : 0 ≤ S) :
    0 < optimum A' cap n S ∧ -log (optimum A' cap n S) ≤
      Resources.constant * Resources.score (dim D) (min S (((n-1:ℕ):ℝ)*cap)) ε n := by
  let _ : Nonempty D := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by norm_num) hs.size)
  have hp := Resources.score_nonneg (dim_pos (n:=D)) hs.range
    (le_min hS (show (0:ℝ) ≤ ((n-1:ℕ):ℝ)*cap by positivity)) (Nat.cast_nonneg n)
  apply ErrorRate.cap (M:=misses A' cap n S) ⟨1,one_possible A' cap n hS⟩
    (mul_nonneg Resources.constant_pos.le hp)
  rintro η ⟨Y,hY,L,T,h,ht,ha,hc,hn⟩ x hx hx0 hx1
  exact h.budget hs ht ⟨hx0,hx1⟩ ha (hc.mono hx) hn

theorem special (hi : IncludesLines A' ε) (hd : 2 ≤ Fintype.card D)
    (he : 1 / 2 < ε) (he' : ε < 1) (cap n : ℕ) (hS : 0 ≤ S) :
    0 < optimum A' cap n S ∧ -log (optimum A' cap n S) ≤ 60 * Arc.rate ε * n := by
  apply Arc.path_exponent (D:=D) (M:=misses A' cap n S)
    ⟨1,one_possible A' cap n hS⟩ _ hd he he'
  rintro η ⟨Y,hY,L,T,h,ht,ha,hc,hn⟩
  exact h.finite_path hi ht ha hc (h.valid.cost_le hn)

end Risk
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
