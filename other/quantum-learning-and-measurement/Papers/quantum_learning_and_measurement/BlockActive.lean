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

public import Papers.quantum_learning_and_measurement.BlockLikelihood

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A branch that stops early

Here the number of charged specimens can depend on the outcome. On a branch
with live set u we do the spectral truncation using only u. In the cross term
the later register j may be summed over the *entire cap*, since a tangent on
an unused specimen gives zero even with a simultaneous insertion elsewhere.
The pivot i stays restricted to u. This asymmetry will retain the expected
number of charged specimens in the information bound.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

variable {d D I A : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  [CStarAlgebra A]
  [PartialOrder A] [StarOrderedRing A]

namespace Active

/-- `restrictOrder` has type `OrderOf u` in A branch that stops early. -/
def restrictOrder (u : Finset I) (o : OrderOf I) : OrderOf u where
  time i := o.time i
  distinct _ _ h := Subtype.ext (o.distinct h)

/-- `restrictWires` has type `Wires u D A` in A branch that stops early. -/
def restrictWires (u : Finset I) (w : Wires I D A) : Wires u D A where
  put i := w.put i
  disjoint h := w.disjoint (fun he => h (Subtype.ext he))

variable (m : Model D d) (w : Wires I D A) (ψ : State A) (u : Finset I)

/-- Missing sites disappear both from the score and from paired insertions. -/
structure Silent : Prop where
  /-- `Silent.single` has type `∀ j, j ∉ u → ∀ B, ψ.val (w.put j (m.tangent B)) = 0`. -/
  single : ∀ j, j ∉ u → ∀ B, ψ.val (w.put j (m.tangent B)) = 0
  /-- `Silent.pair` has type `∀ i j, j ∉ u → i ≠ j → ∀ X B, ψ.val (w.put i X * w.put j
  (m.tangent B)) = 0`. -/
  pair : ∀ i j, j ∉ u → i ≠ j → ∀ X B, ψ.val (w.put i X * w.put j (m.tangent B)) = 0

variable {m w ψ u} [Fintype I]

private theorem subtype_sum {M : Type*} [AddCommMonoid M] (g : I → M)
    (h : ∀ j, j ∉ u → g j = 0) : ∑ j : u, g j = ∑ j, g j := by
  rw [univ_eq_attach, sum_attach]
  exact sum_subset (subset_univ _) fun j _ hj => h j hj

theorem Silent.score_eq (h : Silent m w ψ u) :
    score m (restrictWires u w) ψ = score m w ψ := by
  ext a b
  simp only [score, of_apply, moment_apply, map_sum]
  exact subtype_sum (u := u) (fun j => ψ.val (w.put j (m.tangent (e b a)))) fun j hj =>
    h.single j hj _

omit [Fintype I] in
theorem Silent.swap_zero (h : Silent m w ψ u) {i j : I} (hj : j ∉ u)
    (hij : i ≠ j) (X : Mat D) :
    ψ.R (swap m w i j * w.put i X) = 0 := by
  rw [State.R_eq, swap]
  suffices ψ.val ((∑ a : d, ∑ b : d,
      w.put i (m.tangent (e a b)) * w.put j (m.tangent (e b a))) * w.put i X) = 0 by
    rw [this, Complex.zero_re]
  simp only [Finset.sum_mul, map_sum]
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  rw [(w.disjoint hij.symm _ _).right_comm, ← map_mul]
  exact h.pair i j hj hij _ _

theorem Silent.replace_V (h : Silent m w ψ u) (o : OrderOf I) (i : u) (X : Mat D) :
    ψ.R (V m (restrictWires u w) (restrictOrder u o) i * w.put i X) =
      ψ.R (V m w o i * w.put i X) := by
  simp only [V, Finset.sum_mul, map_sum]
  simp only [later, sum_filter]
  apply subtype_sum (u := u) (fun j => if o.time i < o.time j then
    ψ.R (swap m w i j * w.put i X) else 0)
  intro j hj
  split
  · exact h.swap_zero hj (fun he => hj (he ▸ i.property)) _
  · rfl

/-- The estimate retains the full-cap variance only at charged pivots. -/
theorem Silent.scaled (h : Silent m w ψ u) (o : OrderOf I)
    (r : ℝ) (hr : r = Fintype.card I) :
    2 * Real.sqrt r * (Matrix.trace (score m w ψ * score m w ψ)).re ≤
      32 * u.card * r + ∑ i ∈ u, ψ.R (V m w o i * V m w o i) := by
  rw [← h.score_eq]
  cases isEmpty_or_nonempty (↥u) with
  | inl he =>
    have hu : u = ∅ := eq_empty_of_forall_notMem (fun i hi => he.false ⟨i, hi⟩)
    subst u
    simp [score, moment_apply, Matrix.trace, Matrix.mul_apply]
  | inr he =>
    let v := restrictWires u w
    let s := Resolution.ofHermitian (score_hermitian m v ψ)
    obtain ⟨P, hp, hcut⟩ := branch_cut (restrictOrder u o) s (u.card : ℝ)
      (by rw [Fintype.card_coe])
    have hsum :
        (∑ i : u, ψ.R (V m v (restrictOrder u o) i * v.put i (m.transfer P))) =
        ∑ i ∈ u, ψ.R (V m w o i * w.put i (m.transfer P)) := by
      rw [univ_eq_attach, ← sum_attach u (fun i => ψ.R (V m w o i * w.put i (m.transfer P)))]
      exact sum_congr rfl fun i _ => h.replace_V o i _
    rw [hsum] at hcut
    have hur : (u.card : ℝ) ≤ r := by rw [hr]; exact_mod_cast card_le_univ u
    have hbound := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hur)
      (show (0 : ℝ) ≤ 10 * u.card by positivity)
    let t := 2 * Real.sqrt r
    have ht : 0 ≤ t := by unfold t; positivity
    have hy (i : I) : ‖w.put i (m.transfer P)‖ ^ 2 ≤ 3 :=
      (pow_le_pow_left₀ (norm_nonneg _) (NonUnitalStarAlgHom.norm_apply_le _ _) 2).trans
        (m.norm_transfer_sq hp)
    have hb := sum_le_sum (s := u) fun i _ => ψ.young t ht (V_self m w o i) (hy i)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hb
    have hr₀ : 0 ≤ r := (Nat.cast_nonneg _).trans hur
    apply (mul_le_mul_of_nonneg_left (hcut.trans (add_le_add_left hbound _)) ht).trans
    unfold t at hb ⊢
    linarith only [hb, congrArg (fun x => x * (u.card : ℝ)) (Real.sq_sqrt hr₀)]

variable [DecidableEq I] {Ω : Type*} [Fintype Ω] {t : Tester Ω I A}

/-- A branch cannot see a zero-last-trace tangent at any unconsumed site. -/
def Ignores (t : Tester Ω I A) (m : Model D d) (w : Wires I D A)
    (live : Ω → Finset I) : Prop :=
  ∀ y j, j ∉ live y → ∀ (x : I → Mat D) (B : Mat d), x j = m.signed B →
    t.effect y (w.pack univ x) = 0

omit [DecidableEq I] in
theorem silent_of_ignores (hn : t.Normalized m w) {live : Ω → Finset I} (h : Ignores t m w live)
    {y : Ω} (hy : t.p m w y ≠ 0) : Silent m w (Tester.post hn y) (live y) := by
  classical
  constructor
  · intro j hj B
    apply mul_left_cancel₀ (show (t.p m w y : ℂ) ≠ 0 by exact_mod_cast hy)
    rw [mul_zero, Tester.weighted hn, ← w.pack_sparse j (m.tangent B), Wires.power,
      Wires.pack_mul, Wires.pack_mul]
    apply h y j hj _ B
    simp [Wires.sparse, m.sandwich_tangent]
  · intro i j hj hij X B
    apply mul_left_cancel₀ (show (t.p m w y : ℂ) ≠ 0 by exact_mod_cast hy)
    rw [mul_zero, Tester.weighted hn, ← w.pack_sparse j (m.tangent B), ← w.pack_sparse i X,
      Wires.power, Wires.pack_mul, Wires.pack_mul, Wires.pack_mul]
    apply h y j hj _ B
    simp [Wires.sparse, hij.symm, m.sandwich_tangent]

end Active


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
