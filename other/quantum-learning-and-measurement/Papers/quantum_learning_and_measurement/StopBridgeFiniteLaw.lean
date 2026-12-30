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

public import Papers.quantum_learning_and_measurement.StopBridgeSignPlan

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Prices StopTail
variable {p : Ω → ℝ} {q : ι → ℝ} {f h : Ω → ℝ} {B : Multiset ℕ}
  {flex : Bool} {ε : ℝ}


/-- Fields of `Distribution` for the companion construction: `nonneg`, `mass`. -/
structure Distribution (p : Ω → ℝ) : Prop where
  /-- `Distribution.nonneg` has type `∀ i, 0 ≤ p i`. -/
  nonneg : ∀ i, 0 ≤ p i
  /-- `Distribution.mass` has type `∑ i, p i = 1`. -/
  mass : ∑ i, p i = 1

/-- `avg` is given by `∑ i, f i * p i`. -/
def avg (p f : Ω → ℝ) := ∑ i, f i * p i

/-- `iid` is given by `∏ i, p (ω i)`. -/
def iid (n : ℕ) (p : Ω → ℝ) (ω : Fin n → Ω) := ∏ i, p (ω i)

/-- `pair` is given by `p z.1 * q z.2`. -/
def pair (p : Ω → ℝ) (q : ι → ℝ) (z : Ω × ι) := p z.1 * q z.2

theorem avg_add (p f h : Ω → ℝ) :
    avg p (fun i => f i + h i) = avg p f + avg p h := by
  simp only [avg,add_mul,sum_add_distrib]

theorem avg_sub (p f h : Ω → ℝ) :
    avg p (fun i => f i - h i) = avg p f - avg p h := by
  simp only [avg,sub_mul,sum_sub_distrib]

theorem avg_scale (p f : Ω → ℝ) (a : ℝ) :
    avg p (fun i => a * f i) = a * avg p f := by
  simp only [avg,mul_assoc,Finset.mul_sum]

theorem avg_div (p f : Ω → ℝ) (a : ℝ) :
    avg p (fun i => f i / a) = avg p f / a := by
  simp only [avg,div_mul_eq_mul_div,Finset.sum_div]

theorem avg_pair (p : Ω → ℝ) (q : ι → ℝ) (f : Ω × ι → ℝ) :
    avg (pair p q) f = avg p (fun i => avg q (fun j => f (i,j))) := by
  rw [avg,Fintype.sum_prod_type]
  simp only [avg,pair,Finset.sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem iid_total (n : ℕ) (p : Ω → ℝ) :
    (∑ ω, iid n p ω) = (∑ i, p i)^n := by
  rw [show (∑ ω, iid n p ω) = ∏ _ : Fin n, ∑ i, p i from
    (Fintype.prod_sum (fun (_ : Fin n) (i : Ω) => p i)).symm]
  simp

theorem avg_iid_prod (n : ℕ) (p f : Ω → ℝ) :
    avg (iid n p) (fun ω => ∏ i, f (ω i)) = avg p f ^ n := by
  simp only [avg,iid,← prod_mul_distrib]
  exact iid_total n (fun i => f i * p i)

namespace Distribution

theorem mono (hp : Distribution p) (hf : ∀ i, f i ≤ h i) :
    avg p f ≤ avg p h :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hf i) (hp.nonneg i)

theorem constant (hp : Distribution p) (a : ℝ) : avg p (fun _ => a) = a := by
  rw [avg,← Finset.mul_sum,hp.mass,mul_one]

theorem upper (hp : Distribution p) (hf : ∀ i, f i ≤ b) :
    avg p f ≤ b := (hp.mono hf).trans_eq (hp.constant b)

theorem product (hp : Distribution p) (hq : Distribution q) :
    Distribution (pair p q) := by
  refine ⟨fun i => mul_nonneg (hp.nonneg _) (hq.nonneg _),?_⟩
  simp only [Fintype.sum_prod_type,pair,← Finset.mul_sum,hq.mass,mul_one,hp.mass]

theorem draws (hp : Distribution p) (n : ℕ) : Distribution (iid n p) :=
  ⟨fun _ => prod_nonneg fun _ _ => hp.nonneg _,by rw [iid_total,hp.mass,one_pow]⟩

theorem flip (ha : |a| ≤ 1) : Distribution (flip a) := ⟨flip_nonneg ha,flip_mass _⟩

end Distribution

theorem Plan.distribution (h : Plan flex Ω B P) (θ : ℝ) :
    Distribution (fun i => P i θ) := ⟨fun i => h.nonneg i θ,h.mass θ⟩

end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
