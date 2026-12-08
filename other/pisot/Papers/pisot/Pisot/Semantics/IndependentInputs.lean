/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.Semantics.IndependentPisot
public import Papers.pisot.Pisot.Target

import Papers.pisot.Pisot.FullConjecture
import Papers.pisot.Pisot.TargetStandard
import Papers.pisot.Pisot.SpectralMinimal

public section

noncomputable section

open MeasureTheory
open scoped BigOperators Topology

namespace Papers.pisot.Pisot.Independent.Bridge

open Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [A : AlphabetSize alphabetCard]

theorem expand_eq (s : Substitution) (w : Word) (n : ℕ) :
    Papers.pisot.Pisot.Independent.expand s w n = iterWord s n w := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun v : Word => v.flatMap s) ih

theorem char_eq (s : Substitution) : characteristic s = rationalCharpoly s := by
  apply congrArg Matrix.charpoly
  ext i j
  simp [Matrix.map_apply, incidence_eq_count]

theorem prim_eq (s : Substitution) :
    Papers.pisot.Pisot.Independent.primitive s ↔ IsPrimitive s := by
  constructor
  · rintro ⟨k, hk, h⟩
    refine ⟨k, hk, fun i j => ?_⟩
    have hm (n : ℕ) (v : Population) :
        (pushPopulation s)^[n] v = ((incidence s)^n).mulVec v := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, pow_succ', ← Matrix.mulVec_mulVec]
        rfl
    have he := congrFun (population_iterWord s k [j]) i
    rw [hm, show population [j] = Pi.single j 1 by simp [population, step],
      Matrix.mulVec_single_one, population_apply_count] at he
    change ((iterWord s k [j]).count i : ℤ) = (incidence s ^ k) i j at he
    rw [← he]
    exact_mod_cast List.count_pos_iff.mpr (expand_eq s [j] k ▸ h j i)
  · intro h
    obtain ⟨k, hk, hpos⟩ := primitive_superword_letters s h
    exact ⟨k, hk, fun a b => expand_eq s [a] k ▸ hpos b a⟩

theorem algebraic_eq (s : Substitution) (theta : ℝ) :
    irreduciblePisotAt s theta ↔ IsIrreduciblePisot s theta := by
  rw [isIrreduciblePisot_iff_standard]
  simp only [irreduciblePisotAt, char_eq]

theorem legal_eq (s : Substitution) (w : Word) :
    Papers.pisot.Pisot.Independent.legal s w ↔ LegalWord s w := by
  constructor
  · rintro ⟨a, n, u, v, he⟩
    exact ⟨n, a, u, v, (expand_eq s [a] n).symm.trans he⟩
  · rintro ⟨n, a, u, v, he⟩
    exact ⟨a, n, u, v, (expand_eq s [a] n).trans he⟩

theorem window_eq (x : ℤ → Letter) (j : ℤ) (n : ℕ) :
    block x j n = Papers.pisot.Pisot.Independent.window x j n := by
  apply List.ext_getElem
  · simp [block, Papers.pisot.Pisot.Independent.window]
  · intro i hi hi'
    simp [block, Papers.pisot.Pisot.Independent.window, ← List.map_eq_flatMap]

theorem seq_predicate_eq (s : Substitution) :
    (fun x : ℤ → Letter => ∀ j n, Papers.pisot.Pisot.Independent.legal s
        (Papers.pisot.Pisot.Independent.window x j n)) =
    (fun x : ℤ → Letter => ∀ j n, LegalWord s (block x j n)) := by
  funext x
  apply propext
  simp only [legal_eq, window_eq]

theorem nativeLength_eq (s : Substitution) (theta : ℝ) (ell : Letter → ℝ) :
    goodLength s theta ell ↔ IsPerronLength s theta ell := by
  have hl (w : Word) : (w.map ell).sum = physicalHeight ell (population w) := by
    induction w with
    | nil => simp [population]
    | cons i w ih => simp [population, ih]
  have hlen (a : Letter) :
      ((s a).map ell).sum = ∑ i, ell i * (incidence s i a : ℝ) := by
    rw [hl]
    simp [physicalHeight, Papers.pisot.Pisot.Perron.populationHeight, Algebra.smul_def, incidence,
        mul_comm]
  simp only [goodLength, IsPerronLength, hlen]

omit A in
theorem osc_angular (w t : ℝ) :
    Papers.pisot.Pisot.Independent.osc (w / (2 * Real.pi)) t =
      Complex.exp (Complex.I * (w : ℂ) * (t : ℂ)) := by
  unfold Papers.pisot.Pisot.Independent.osc
  congr 1
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hpi]

theorem symbolic_from_native (s : Substitution) (hs : SymbolicPurePoint s) :
    Papers.pisot.Pisot.Independent.symbolic s := by
  unfold Papers.pisot.Pisot.Independent.symbolic Papers.pisot.Pisot.Independent.Seq
  rw [seq_predicate_eq s]
  obtain ⟨mu, hm, hu, hd⟩ := hs
  refine ⟨shift s, (fun x i => ?_), ⟨mu, hm, hu⟩, ?_⟩
  · change x.val (1 + i) = x.val (i + 1)
    rw [add_comm]
  · intro nu hnu
    obtain rfl := hu nu hnu
    apply hd.mono
    apply Submodule.span_mono
    rintro f ⟨_, z, hz, hf⟩
    obtain ⟨w, hw⟩ := (Complex.norm_eq_one_iff z).mp hz
    refine ⟨w / (2 * Real.pi), ?_⟩
    rw [osc_angular, Complex.ofReal_one, mul_one, mul_comm Complex.I, hw]
    exact hf

omit A in
theorem symbolic_and_lengths :
    ∀ (d : ℕ), 0 < d → ∀ (s : Rule d) (theta : ℝ),
      (∀ a, s a ≠ []) → Papers.pisot.Pisot.Independent.primitive s → irreduciblePisotAt s theta →
      Papers.pisot.Pisot.Independent.symbolic s ∧ ∃ ell, goodLength s theta ell := by
  intro d hd s theta _ hprim hpis
  let _ : AlphabetSize d := ⟨hd⟩
  have hp := (prim_eq s).mp hprim
  have hP := (algebraic_eq s theta).mp hpis
  obtain ⟨hs, ⟨ell, he⟩, _⟩ := native_irreducible_pisot s theta hp hP
  exact ⟨symbolic_from_native s hs, ell, (nativeLength_eq s theta ell).mpr he⟩

example {d : ℕ} (s : Rule d) : BorelSpace (Papers.pisot.Pisot.Independent.Seq s) := inferInstance
example {d : ℕ} (s : Rule d) (ell : Alphabet d → ℝ) :
    BorelSpace (Papers.pisot.Pisot.Independent.Strip s ell) := inferInstance


end Papers.pisot.Pisot.Independent.Bridge
