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

public import Papers.quantum_learning_and_measurement.StopBridgeSecantAgreement

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
namespace Secant
variable {A B C Z : Mat α} {D R : Mat β} {r s t u k l δ κ ε : ℝ}
variable {F : Time → Mat α} {G : Time → Mat β}

open Declared
variable {I J : Type} [DecidableEq α] {S : Set (List I)} {B₀ : Blocks I E}
  {ρ : J → E} {X : E → Mat α} {P : Ω → E → ℝ}
variable {C₀ : Blocks I Time} {P₀ : Ω → Time → ℝ} {c : I → ℝ}
/-- `envelope` is given by `∀ i {β : Type} [Fintype β] [DecidableEq β] {Y : Time → Mat β}, B i β Y
→ ∃ Z : Mat β, Z.trace = 1 ∧ Contact Z Y t u δ (c i)`. -/
def envelope (B : Blocks I Time) (c : I → ℝ) (t u δ : ℝ) :=
  ∀ i {β : Type} [Fintype β] [DecidableEq β] {Y : Time → Mat β},
    B i β Y → ∃ Z : Mat β, Z.trace = 1 ∧ Contact Z Y t u δ (c i)

/-- `charge` is given by `(l.map (fun i => 4*c i)).prod`. -/
def charge (c : I → ℝ) (l : List I) := (l.map (fun i => 4*c i)).prod

/-- `spread` is given by `|slope P false t - slope P true u|`. -/
def spread (P : Time → ℝ) (t u : ℝ) := |slope P false t - slope P true u|

omit [Fintype Ω] in
theorem merge [Fintype ι] (G : ι → Ω → Time → ℝ) (y : Ω) (t u : ℝ) :
    spread (marginal G y) t u ≤ ∑ i, spread (G i y) t u := by
  simp only [spread,slope,marginal,smul_sum,← Finset.sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

theorem read_bound {H : Ω → Mat α} (hh : POVM H) (hz : Contact Z F t u δ k)
    (hd : 0 ≤ δ) (hk : 0 ≤ k) (h : k ≤ r) (y : Ω) :
    spread (fun x => rp (H y) (F x)) t u ≤ δ*r * Z.trace.re := by
  have hb : rp (H y) Z ≤ Z.trace.re := by
    have hs : ∑ y, rp (H y) Z = Z.trace.re := hh.read_total (fun _ => Z) 0
    exact (single_le_sum (f:=fun i => rp (H i) Z)
      (fun i _ => rp_nonneg (hh.positive i) hz.positive) (mem_univ y)).trans_eq hs
  exact (hz.read (hh.positive y)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left h hd) hb
      (rp_nonneg (hh.positive y) hz.positive) (mul_nonneg hd (hk.trans h)))

theorem bound (h : Protocol C₀ Ω S F P₀) (hc : envelope C₀ c t u δ)
    (h₀ : ∀ i, 0 ≤ c i) (hd : Close t u δ)
    (hk : 0 ≤ k) (hz : Contact Z F t u δ k) (hr : ∀ l ∈ S, k * charge c l ≤ r) (y : Ω) :
    spread (P₀ y) t u ≤ δ*r * Z.trace.re := by
  induction h generalizing k with
  | measure _ hl hh =>
    exact read_bound hh hz hd.pos.le hk (by simpa [charge] using hr [] hl) y
  | @process α J _ _ _ A _ _ C S X P hc _ ih =>
    refine (merge P y t u).trans ?_
    refine (sum_le_sum fun i _ => ih i hk (hz.push (C i)) hr).trans_eq ?_
    rw [← Finset.mul_sum]
    exact congrArg (δ*r * ·) (hc.mass_preserved (fun _ => Z) 0)
  | step i hy _ ih =>
    obtain ⟨R,ht,hR⟩ := hc i hy
    have he := ih (mul_nonneg (mul_nonneg (by norm_num) hk) (h₀ i))
      (hz.tensor hR hd hk (h₀ i)) (fun l hl => by
        have hs := hr (i::l) hl
        simp only [charge,List.map_cons,List.prod_cons] at hs ⊢
        exact le_trans (by apply le_of_eq; ring) hs)
    rwa [trace_kronecker,ht,mul_one] at he

end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
