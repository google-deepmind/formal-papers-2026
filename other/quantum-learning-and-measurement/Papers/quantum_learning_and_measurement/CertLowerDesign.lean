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

public import Papers.quantum_learning_and_measurement.CertLowerColumn

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite weighted complex projective two-designs

The only moment hypothesis is the usual entrywise symmetric-subspace
identity. Both first moments and the scalar second moment follow from it.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.Certification

variable {X n : Type}

/-- `project` is given by `v * vᴴ`. -/
def project (v : Col n) : Mat n := v * vᴴ

variable [Fintype n]

/-- `dim` is given by `Fintype.card n`. -/
def dim (n : Type) [Fintype n] : ℝ := Fintype.card n

/-- `den` is given by `dim n * (dim n + 1)`. -/
def den (n : Type) [Fintype n] : ℝ := dim n * (dim n + 1)

lemma dim_pos [Nonempty n] : 0 < dim n :=
  Nat.cast_pos.mpr Fintype.card_pos

lemma den_pos [Nonempty n] : 0 < den n := by
  have hd := dim_pos (n := n)
  unfold den
  positivity

lemma project_idem {v : Col n} (hv : weight v = 1) : project v * project v = project v := by
  have h : vᴴ * v = 1 := by
    ext ⟨⟩ ⟨⟩
    change pair v v = _
    rw [pair_self,hv,Complex.ofReal_one,Matrix.one_apply_eq]
  rw [project,← Matrix.mul_assoc,Matrix.mul_assoc v vᴴ v,h,Matrix.mul_one]

omit [Fintype n] in
lemma project_hermitian (v : Col n) : (project v)ᴴ = project v := by
  rw [project,conjTranspose_mul,conjTranspose_conjTranspose]

variable [Fintype X] [DecidableEq n]

/-- Fields of `TwoDesign` for finite weighted complex projective two-designs: `nonneg`, `total`,
`unit`, `second`. -/
structure TwoDesign (π : X → ℝ) (v : X → Col n) : Prop where
  /-- `TwoDesign.nonneg` has type `∀ x, 0 ≤ π x`. -/
  nonneg : ∀ x, 0 ≤ π x
  /-- `TwoDesign.total` has type `∑ x, π x = 1`. -/
  total : ∑ x, π x = 1
  /-- `TwoDesign.unit` has type `∀ x, weight (v x) = 1`. -/
  unit : ∀ x, weight (v x) = 1
  /-- `TwoDesign.second` in finite weighted complex projective two-designs. -/
  second : ∀ i j k l,
    (∑ x, (π x : ℂ) * (project (v x) i j * project (v x) k l)) =
      ((1 : Mat n) i j * (1 : Mat n) k l + (1 : Mat n) i l * (1 : Mat n) k j) / den n

variable {π : X → ℝ} {v : X → Col n}

lemma TwoDesign.twirl (h : TwoDesign π v) (A : Mat n) :
    ∑ x, (π x:ℂ) • (project (v x) * A * project (v x)) =
      (den n : ℂ)⁻¹ • (A + A.trace • (1 : Mat n)) := by
  ext i l
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.mul_apply,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (k j : n) :
      (∑ x, (π x:ℂ) * (project (v x) i j * A j k * project (v x) k l)) =
        A j k * (((1 : Mat n) i j * (1 : Mat n) k l +
          (1 : Mat n) i l * (1 : Mat n) k j) / den n) := by
    rw [← h.second,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have swap (k : n) : (∑ x, ∑ j, (π x:ℂ) * (project (v x) i j * A j k * project (v x) k l)) =
      ∑ j, A j k * (((1 : Mat n) i j * (1 : Mat n) k l +
          (1 : Mat n) i l * (1 : Mat n) k j) / den n) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => he k j
  simp_rw [swap]
  simp only [← mul_div_assoc,← Finset.sum_div,mul_add,Finset.sum_add_distrib]
  have f : (∑ k, ∑ j, A j k * ((1 : Mat n) i j * (1 : Mat n) k l)) = A i l := by
    simp [Matrix.one_apply,mul_ite]
  have g : (∑ k, ∑ j, A j k * ((1 : Mat n) i l * (1 : Mat n) k j)) =
      A.trace * (1 : Mat n) i l := by
    by_cases hil : i = l <;> simp [Matrix.one_apply,mul_ite,hil,Matrix.trace]
  rw [f,g,div_eq_mul_inv,mul_comm,mul_add]

variable [Nonempty n]

theorem TwoDesign.mean (h : TwoDesign π v) :
    ∑ x, (π x:ℂ) • project (v x) = (dim n : ℂ)⁻¹ • (1 : Mat n) := by
  have ht := h.twirl 1
  simp only [Matrix.mul_one,fun x => project_idem (h.unit x),trace_one] at ht
  rw [ht,← one_smul ℂ (1 : Mat n),smul_smul,← add_smul,smul_smul]
  have hd := dim_pos (n := n)
  have hd' : (dim n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hd'' : (1 + (dim n:ℂ)) ≠ 0 := by
    exact_mod_cast (by positivity : 1 + dim n ≠ 0)
  congr 1
  · rw [den,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one]
    change _ * (1 + (dim n : ℂ)*1) = _
    rw [mul_one,add_comm (1:ℂ)] at *
    field_simp
  · rw [one_smul]


end Phase.Certification

end

end Papers.quantum_learning_and_measurement
