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

public import Papers.quantum_learning_and_measurement.StopBridgeMachineWeak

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

namespace Loop.Campaign
open Engine
variable {U : Campaign D H cap S}

open Build
variable {b k L : ℕ} {Q : ℝ} {perfect : Bool} {M : Set ℝ}


open Asymptotics
variable {ι : Type} {l : Filter ι} {e : ι → ℝ}

theorem rates (D : ι → Type) [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]
    (A : ∀ x, Mat (D x × D x) → Prop) (he : Tendsto e l (𝓝[>] 0))
    (hd : Tendsto (fun x => dim (D x) * (e x) ^ 2) l atTop)
    (ha : ∀ᶠ x in l, Standard (A x) (e x) ∧ ∀ J, A x J → ChannelFault (D x) (e x) J) :
    let all := fun x => sInf (trials (A x) (Fintype.card (D x)))
    let one := fun x => sInf (trials (A x) 1)
    all =Θ[l] (fun x => 1/e x) ∧ one =Θ[l] (fun x => 1/(e x)^2) ∧ all =o[l] one := by
  have hp : ∀ᶠ x in l, 0 < e x := (tendsto_nhdsWithin_iff.mp he).2
  have ha₀ := Weak.range_theta Resources.constant_pos hp (ha.mono fun _ h => broad h.1 h.2)
  have hb : ∀ᶠ x in l, Weak.range ((e x)^2) (2*Resources.constant) (trials (A x) 1) := by
    filter_upwards [ha,hp,Filter.tendsto_atTop.mp hd 1] with x h hx hu
    exact small h.1 h.2 ((div_le_iff₀ (by positivity)).mpr hu)
  have hb₀ := Weak.range_theta (mul_pos (by norm_num) Resources.constant_pos)
    (hp.mono fun _ h => pow_pos h 2) hb
  exact ⟨ha₀,hb₀,(ha₀.trans_isLittleO (Weak.reciprocal he)).trans_isTheta hb₀.symm⟩

theorem channel_rates (D : ι → Type) [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]
    (he : Tendsto e l (𝓝[>] 0)) (hd : Tendsto (fun x => dim (D x) * (e x) ^ 2) l atTop) :
    let all := fun x => sInf (trials (ChannelFault (D x) (e x)) (Fintype.card (D x)))
    let one := fun x => sInf (trials (ChannelFault (D x) (e x)) 1)
    all =Θ[l] (fun x => 1/e x) ∧ one =Θ[l] (fun x => 1/(e x)^2) ∧ all =o[l] one := by
  apply rates D (fun x => ChannelFault (D x) (e x)) he hd
  obtain ⟨ht,hp⟩ := tendsto_nhdsWithin_iff.mp he
  have h₀ : ∀ᶠ x in l, 0 < e x := hp
  filter_upwards [h₀,ht.eventually_le_const zero_lt_one,Filter.tendsto_atTop.mp hd 2]
    with x hx hu hg
  have hd' : 2 ≤ dim (D x) := hg.trans (mul_le_of_le_one_right
    (show 0 ≤ dim (D x) by unfold dim;positivity) (by nlinarith))
  unfold dim at hd'
  exact ⟨Standard.channels (by exact_mod_cast hd') hx hu,fun _ h => h⟩

end Loop.Campaign
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
