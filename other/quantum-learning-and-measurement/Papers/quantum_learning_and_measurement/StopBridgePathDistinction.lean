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

public import Papers.quantum_learning_and_measurement.StopBridgePathWeak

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

open Phase.Certification.Finite
open Engine.Machine

namespace Path

variable {P : Family D}


/-- `trials` is given by `budgets true A (Weak.miss (dim D)) P`. -/
def trials (A : Mat (D × D) → Prop) (P : Family D) :=
  budgets true A (Weak.miss (dim D)) P

theorem broad (hs : Standard A' ε) (ha : ∀ J, A' J → ChannelFault D ε J) :
    Weak.range ε Resources.constant (trials A' (all D)) := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by have := hs.size;omega)
  have hp : Physical A' := fun J hj => (ha J hj).1
  apply Weak.range_of Resources.constant_pos hs.range hs.upper
  · exact budgets_iff.mpr ⟨_,errors_all (wide ha hs.range hs.upper),le_rfl⟩
  intro x hx
  obtain ⟨n,h,hn⟩ := budgets_iff.mp hx
  exact (Weak.necessary hs (all_risk hp h)).trans
    (mul_le_mul_of_nonneg_left hn Resources.constant_pos.le)

theorem small (hs : Standard A' ε) (ha : ∀ J, A' J → ChannelFault D ε J)
    (hd : 1 / ε ^ 2 ≤ dim D) :
    Weak.range (ε^2) (2*Resources.constant) (trials A' (registers D 2)) := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by have := hs.size;omega)
  have hp : Physical A' := fun J hj => (ha J hj).1
  have hc := mul_pos (by norm_num : (0:ℝ) < 2) Resources.constant_pos
  have he := hs.range
  apply Weak.range_of hc (by positivity) (by nlinarith [hs.upper])
  · exact budgets_iff.mpr ⟨_,narrow ha he hs.upper,le_rfl⟩
  intro x hx
  obtain ⟨n,h,hn⟩ := budgets_iff.mp hx
  have hk : Build.capacity D 2 ≤ 1 := min_le_left _ _
  exact (Weak.qubit_necessary hs (width_risk hp h) hk hd).trans
    (mul_le_mul_of_nonneg_left hn hc.le)

open Asymptotics
variable {ι : Type} {l₀ : Filter ι} {e : ι → ℝ}

theorem rates (D : ι → Type) [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]
    (A : ∀ x, Mat (D x × D x) → Prop) (he : Tendsto e l₀ (𝓝[>] 0))
    (hd : Tendsto (fun x => dim (D x) * (e x) ^ 2) l₀ atTop)
    (ha : ∀ᶠ x in l₀, Standard (A x) (e x) ∧ ∀ J, A x J → ChannelFault (D x) (e x) J) :
    let wide := fun x => sInf (trials (A x) (all (D x)))
    let one := fun x => sInf (trials (A x) (registers (D x) 2))
    wide =Θ[l₀] (fun x => 1/e x) ∧ one =Θ[l₀] (fun x => 1/(e x)^2) ∧ wide =o[l₀] one := by
  have hp : ∀ᶠ x in l₀, 0 < e x := (tendsto_nhdsWithin_iff.mp he).2
  have ha₀ := Weak.range_theta Resources.constant_pos hp (ha.mono fun _ h => broad h.1 h.2)
  have hb : ∀ᶠ x in l₀, Weak.range ((e x)^2) (2*Resources.constant)
      (trials (A x) (registers (D x) 2)) := by
    filter_upwards [ha,hp,Filter.tendsto_atTop.mp hd 1] with x h hx hu
    exact small h.1 h.2 ((div_le_iff₀ (by positivity)).mpr hu)
  have hb₀ := Weak.range_theta (mul_pos (by norm_num) Resources.constant_pos)
    (hp.mono fun _ h => pow_pos h 2) hb
  exact ⟨ha₀,hb₀,(ha₀.trans_isLittleO (Weak.reciprocal he)).trans_isTheta hb₀.symm⟩

end Path
end Experiment
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
