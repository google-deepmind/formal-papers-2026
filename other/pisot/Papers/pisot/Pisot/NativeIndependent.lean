/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.NativeNoSmall
public import Papers.pisot.Pisot.General.PrefixIndependence

public section

/-! Cyclicity of every nonzero actual Laurent chain in arbitrary dimension.
We first work in ordinary polynomials and then undo the monomial translation.
No finiteness assertion for a balanced-pair algorithm is assumed. -/

noncomputable section
namespace Papers.pisot.Pisot.Native

open scoped BigOperators
open Matrix

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

theorem native_ordinary_iterates_fraction_independent
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hP : IsIrreduciblePisot σ β) (hℓ : IsPerronLength σ β ℓ)
    (Q : Letter → OrdinaryPolynomial) (hQ : Q ≠ 0) :
    LinearIndependent (FractionRing Laurent)
      (fun j : Fin (Fintype.card Letter - 1) => fun i : Letter =>
        algebraMap OrdinaryPolynomial (FractionRing Laurent)
          ((ordinaryEdgeSubstitution σ)^[j.val] Q i)) := by
  classical
  let F := FractionRing Laurent
  let a := algebraMap OrdinaryPolynomial F
  let P (n : ℕ) : Letter → F := fun i => a ((ordinaryEdgeSubstitution σ)^[n] Q i)
  have h0 : P 0 ≠ 0 := by
    intro hz
    apply hQ
    funext i
    exact (IsFractionRing.injective OrdinaryPolynomial F)
      ((congrFun hz i).trans (map_zero a).symm)
  apply Papers.pisot.Pisot.General.Cyclicity.independent_prefix_of_no_next_mem P _ h0
  intro r hr hrd hind hmem
  let : NeZero r := ⟨hr.ne'⟩
  let B : Matrix Letter (Fin r) OrdinaryPolynomial :=
    fun i j => (ordinaryEdgeSubstitution σ)^[j.val] Q i
  have hB : LinearIndependent F (B.map a).col := hind
  have hcount : Fintype.card (Fin r) + 1 < Fintype.card Letter := by
    rw [Fintype.card_fin]
    omega
  apply native_no_small_stable_ordinary_columns σ β ℓ hP hℓ hcount B hB
  intro j
  have he : (fun i => a (ordinaryEdgeSubstitution σ (B.col j) i)) = P (j.val + 1) := by
    simp only [P, Function.iterate_succ_apply']
    rfl
  change (fun i => a (ordinaryEdgeSubstitution σ (B.col j) i)) ∈
    Submodule.span F (Set.range fun k : Fin r => P k.val)
  rw [he]
  by_cases hj : j.val + 1 < r
  · exact Submodule.subset_span ⟨⟨j.val + 1,hj⟩,rfl⟩
  · have heq : j.val + 1 = r := by omega
    rw [heq]
    exact hmem

theorem mvEmbed_iterate_ordinaryEdgeSubstitution (σ : Substitution)
    (Q : Letter → OrdinaryPolynomial) (n : ℕ) :
    (fun i => mvEmbed ((ordinaryEdgeSubstitution σ)^[n] Q i)) =
      (edgeSubstitution σ)^[n] (fun i => mvEmbed (Q i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    funext i
    rw [mvEmbed_ordinaryEdgeSubstitution]
    exact congrFun (congrArg (edgeSubstitution σ) ih) i

theorem iterate_alpha_monomial (σ : Substitution) (n : ℕ) (u : Population) :
    (alpha σ)^[n] (monomial u) = monomial ((pushPopulation σ)^[n] u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, alpha_monomial, Function.iterate_succ_apply']

/-- The first d-1 iterates of every nonzero native chain are independent.
Closure is only needed later to identify their span with the boundary kernel. -/
theorem native_initial_iterates_fraction_independent
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hP : IsIrreduciblePisot σ β) (hℓ : IsPerronLength σ β ℓ)
    (C : Chain) (hC : C ≠ 0) :
    LinearIndependent (FractionRing Laurent)
      (fun j : Fin (Fintype.card Letter - 1) => fun i : Letter =>
        algebraMap Laurent (FractionRing Laurent) ((edgeSubstitution σ)^[j.val] C i)) := by
  classical
  let F := FractionRing Laurent
  let a := algebraMap Laurent F
  obtain ⟨t,Q,hQ⟩ := simultaneous_ordinary_lift C
  have hQ0 : Q ≠ 0 := by
    intro hz
    apply hC
    funext i
    have he : monomial t * C i = 0 := by rw [← hQ i, hz]; simp
    exact (mul_eq_zero.mp he).resolve_left (native_monomial_ne_zero t)
  have hi := native_ordinary_iterates_fraction_independent σ β ℓ hP hℓ Q hQ0
  let v (j : Fin (Fintype.card Letter - 1)) : Letter → F :=
    fun i => a ((edgeSubstitution σ)^[j.val] C i)
  have hc (n : ℕ) : a ((alpha σ)^[n] (monomial t)) ≠ 0 := by
    intro hz
    have hzero := (IsFractionRing.injective Laurent F) (hz.trans (map_zero a).symm)
    rw [iterate_alpha_monomial] at hzero
    exact native_monomial_ne_zero _ hzero
  let w (j : Fin (Fintype.card Letter - 1)) : Fˣ :=
    Units.mk0 (a ((alpha σ)^[j.val] (monomial t))) (hc j.val)
  have he : w • v =
      (fun j : Fin (Fintype.card Letter - 1) => fun i : Letter =>
        algebraMap OrdinaryPolynomial F ((ordinaryEdgeSubstitution σ)^[j.val] Q i)) := by
    funext j i
    change a ((alpha σ)^[j.val] (monomial t)) * a ((edgeSubstitution σ)^[j.val] C i) = _
    rw [← map_mul, ordinary_algebraMap_fraction]
    apply congrArg a
    have hz := mvEmbed_iterate_ordinaryEdgeSubstitution σ Q j.val
    rw [funext hQ, iterate_edgeSubstitution_semilinear] at hz
    exact (congrFun hz i).symm
  apply (LinearIndependent.units_smul_iff v w).mp
  rw [he]
  exact hi


end Papers.pisot.Pisot.Native
