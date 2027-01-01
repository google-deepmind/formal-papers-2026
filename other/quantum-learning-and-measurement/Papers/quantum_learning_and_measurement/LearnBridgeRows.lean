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

public import Papers.quantum_learning_and_measurement.LearnBridgeLayers
public import Papers.quantum_learning_and_measurement.LearnBridgeFalling

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A state-independent bound on the measured layer

For every density matrix and every block length the probability of
using more than l private levels is at most choose(t,l+1)/(l+1)!.
The proof uses only tensor powers, the chain coloring and the weighted
dimension comparison.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

variable {D : Type*} [Fintype D] [DecidableEq D] {t l : ℕ}
  {P Q : Mat (Fin t → D)}

/-- `Mixed` is given by `0 ≤ ρ ∧ Matrix.trace ρ = 1`. -/
def Mixed (ρ : Mat D) : Prop := 0 ≤ ρ ∧ Matrix.trace ρ = 1

/-- `mass` is given by `(Matrix.trace (E * X)).re`. -/
def mass (E X : Mat D) : ℝ := (Matrix.trace (E * X)).re

omit [DecidableEq D] in
theorem mass_nonneg {E X : Mat D} (he : 0 ≤ E) (hx : 0 ≤ X) : 0 ≤ mass E X := by
  classical
  exact (Complex.nonneg_iff.mp (Registers.trace_positive he hx)).1

omit [DecidableEq D] in
theorem mass_sum {ι : Type*} (s : Finset ι) (F : ι → Mat D) (X : Mat D) :
    mass (∑ i ∈ s, F i) X = ∑ i ∈ s, mass (F i) X := by
  simp only [mass, Finset.sum_mul, trace_sum, Complex.re_sum]

omit [DecidableEq D] in
theorem mass_smul (c : ℝ) (E X : Mat D) : mass (c • E) X = c * mass E X := by
  classical
  rw [mass, smul_mul_assoc, trace_smul, Complex.real_smul, Complex.re_ofReal_mul, mass]

/-- `select` is given by `diagonal (fun i => if i ∈ s then 1 else 0)`. -/
def select (s : Finset D) : Mat D :=
  diagonal (fun i => if i ∈ s then 1 else 0)

theorem select_projection (s : Finset D) : IsStarProjection (select s) := by
  constructor
  · unfold IsIdempotentElem select
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  · unfold IsSelfAdjoint select
    rw [star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    funext i
    simp [star_ite]

theorem select_comm (s : Finset D) (r : D → ℂ) : Commute (select s) (diagonal r) := by
  change select s * diagonal r = diagonal r * select s
  rw [select, diagonal_mul_diagonal, diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i => mul_comm _ _)

theorem select_mass (s : Finset D) (r : D → ℝ) :
    mass (select s) (diagonal (fun i => (r i : ℂ))) = ∑ i ∈ s, r i := by
  rw [mass, select, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
  simp [ite_mul, apply_ite Complex.re]

namespace Covers

theorem diagonal_tail (hp : Covers l P) {p : D → ℝ} (h₀ : ∀ a, 0 ≤ p a)
    (ht : ∑ a, p a = 1) :
    mass (1 - P) (copies t (diagonal (fun a => (p a : ℂ)))) ≤
      (t.choose (l + 1) : ℝ) / (l + 1).factorial := by
  classical
  let R := select (falling D t (l + 1))
  let X := diagonal (fun a => (p a : ℂ))
  have hx : 0 ≤ X := (Matrix.PosSemidef.diagonal
    (show 0 ≤ (fun a => (p a : ℂ)) from fun i => by simpa using h₀ i)).nonneg
  have hin : ∀ B, B * (1 - P) = B → B * R = 0 → B = 0 := by
    intro B hb hr
    apply block_zero (l := l)
    · intro i v hv
      have h := congrArg (fun M => M i v) hr
      have hm : v ∈ falling D t (l + 1) := mem_filter.mpr ⟨mem_univ _, hv⟩
      simpa only [R, select, mul_diagonal, hm, ↓reduceIte, mul_one, Matrix.zero_apply] using h
    · intro G
      rw [← hb, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hp.fix, sub_self,
        Matrix.mul_zero]
  have hdiag : copies t X = diagonal (fun v => (iid p v : ℂ)) := by
    simp only [X, copies_diagonal, iid, Complex.ofReal_prod]
  have hcomm : Commute R (copies t X) := hdiag.symm ▸ select_comm _ _
  apply (weighted_compression hp.complement (select_projection _) (copies_nonneg t hx)
    (hp.complement_comm X) hcomm hin).trans
  change mass (select _) (copies t X) ≤ _
  rw [hdiag, select_mass]
  exact falling_probability t _ h₀ ht

theorem tail (hp : Covers l P) {ρ : Mat D} (hρ : Mixed ρ) :
    mass (1 - P) (copies t ρ) ≤ (t.choose (l + 1) : ℝ) / (l + 1).factorial := by
  have h := Matrix.nonneg_iff_posSemidef.mp hρ.1
  let p := h.isHermitian.eigenvalues
  let U : Mat D := h.isHermitian.eigenvectorUnitary
  let X := diagonal (fun i => (p i : ℂ))
  have he : ρ = U * X * star U := by
    rw [h.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have hu : star U * U = 1 := Unitary.coe_star_mul_self _
  have hs : ∑ i, p i = 1 := by
    have hh : (∑ i, (p i : ℂ)) = 1 := h.isHermitian.trace_eq_sum_eigenvalues.symm.trans hρ.2
    exact_mod_cast hh
  have ha := hp.diagonal_tail h.eigenvalues_nonneg hs
  rw [he, copies_mul, copies_mul, star_eq_conjTranspose, copies_star,
    ← star_eq_conjTranspose, mass, ← mul_assoc, ← mul_assoc,
    (hp.complement_comm U).eq, trace_mul_cycle, ← mul_assoc,
    copies_unitary t hu, one_mul]
  exact ha

omit [DecidableEq D] in
theorem row_bound (hp : Covers l P) (hq : Covers (l + 1) Q) {ρ : Mat D} (hρ : Mixed ρ) :
    mass (Q - P) (copies t ρ) ≤ (t.choose (l + 1) : ℝ) / (l + 1).factorial := by
  classical
  exact (trace_mono (copies_nonneg t hρ.1) (sub_le_sub hq.proj.le_one le_rfl)).trans (hp.tail hρ)

end Covers


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
