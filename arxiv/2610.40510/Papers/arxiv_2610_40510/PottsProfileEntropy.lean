module

/-
Formalization of Lemma 4.12 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.PottsSwapEntropy
import Papers.arxiv_2610_40510.PlantedPinningCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Conditional entropy on matchings of a fixed color profile

The permutation lift still works in the presence of monochromatic edges. A block of
size below a cutoff contributes at most the cutoff times the oscillation bound, so
no minimum color frequency is required.
-/

public section
namespace Papers.arxiv_2610_40510.PottsEntropy
open Finset
open scoped Finset Nat

variable {q n d : ℕ} {L B : ℝ}

private lemma sum_injection {ι J : Type*} [Fintype ι] [Fintype J] (e : ι → J)
    (he : Function.Injective e) {f : J → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ i, f (e i) ≤ ∑ j, f j := by
  classical
  rw [← sum_image (f := f) (s := univ) (Function.Injective.injOn he)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hf _

private lemma block_bound {J : Type*} [Fintype J] {k : ℕ} (e : Fin k → J)
    (he : Function.Injective e) {f : J → J → ℝ} (hL : 0 ≤ L) (hB : 0 < B)
    (hf : ∀ x y, |f x y| ≤ L) :
    (k : ℝ)⁻¹ * ∑ i, ∑ j, f (e i) (e j) ≤
      B * L + B⁻¹ * ∑ x, ∑ y, |f x y| := by
  have hnn : 0 ≤ ∑ x, ∑ y, |f x y| := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  by_cases hk : (k : ℝ) ≤ B
  · have h : ∑ i, ∑ j, f (e i) (e j) ≤ ∑ _ : Fin k, ∑ _ : Fin k, L :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => (le_abs_self _).trans (hf _ _)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    refine (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)).trans
      (le_add_of_le_of_nonneg ?_ (by positivity))
    by_cases h0 : (k : ℝ) = 0
    · simp [h0, mul_nonneg hB.le hL]
    · rw [inv_mul_cancel_left₀ h0]
      exact mul_le_mul_of_nonneg_right hk hL
  · have hu : ∑ i, ∑ j, f (e i) (e j) ≤ ∑ x, ∑ y, |f x y| := by
      refine le_trans (b := ∑ i, ∑ y, |f (e i) y|) (sum_le_sum fun i _ => ?_)
        (sum_injection e he (fun _ => sum_nonneg fun _ _ => abs_nonneg _))
      exact (sum_le_sum fun j _ => le_abs_self (f (e i) (e j))).trans
        (sum_injection e he (f := fun y => |f (e i) y|) fun _ => abs_nonneg _)
    refine le_add_of_nonneg_of_le (by positivity) ?_
    exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (k : ℝ)⁻¹)).trans
      (mul_le_mul_of_nonneg_right (by
        simpa only [one_div] using one_div_le_one_div_of_le hB (not_le.mp hk).le) hnn)

/-- Total absolute change of the log weight over ordered half-edge switches. -/
@[expose] noncomputable def switchVariation (f : RegPairing d n → ℝ)
    (g : RegPairing d n) : ℝ :=
  ∑ i, ∑ j, |Real.log (f g) - Real.log (f (switchPairing g i j))|

private lemma lift_cost (σ : Fin n → Fin q) (g : RegPairing d n)
    (ω : ProdPerm (fun a => d * vertexSpinCount σ a))
    {f : RegPairing d n → ℝ} (hf : 0 < f (liftPairing σ g ω))
    (hL : 0 ≤ L) (hB : 0 < B) (hb : ∀ i j, |Real.log (f (liftPairing σ g ω)) -
      Real.log (f (switchPairing (liftPairing σ g ω) i j))| ≤ L) :
    (∑ a, ((d * vertexSpinCount σ a : ℕ) : ℝ)⁻¹ *
      ∑ i : Fin (d * vertexSpinCount σ a), ∑ j : Fin (d * vertexSpinCount σ a),
        f (liftPairing σ g ω) * (Real.log (f (liftPairing σ g ω)) -
          Real.log (f (liftPairing σ g (Function.update ω a (ω a * Equiv.swap i j)))))) ≤
      f (liftPairing σ g ω) * (q * (B * L + B⁻¹ * switchVariation f (liftPairing σ g ω))) := by
  let m := liftPairing σ g ω
  have he : q * (B * L + B⁻¹ * switchVariation f m) =
      ∑ _ : Fin q, (B * L + B⁻¹ * switchVariation f m) := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  change _ ≤ f m * (q * (B * L + B⁻¹ * switchVariation f m))
  rw [he, mul_sum]
  refine sum_le_sum fun a _ => ?_
  let e := fun i => (colorHalfEdgeEquiv σ a (ω a i)).1
  have hi : Function.Injective e := fun _ _ h =>
    (ω a).injective ((colorHalfEdgeEquiv σ a).injective (Subtype.ext h))
  let F := fun i j => Real.log (f m) - Real.log (f (switchPairing m i j))
  have h := mul_le_mul_of_nonneg_left (block_bound e hi (f := F) hL hB hb) hf.le
  refine le_trans (le_of_eq ?_) h
  rw [mul_left_comm (f (liftPairing σ g ω)), mul_sum _ _ (f (liftPairing σ g ω))]
  apply congrArg (fun z : ℝ => ((d * vertexSpinCount σ a : ℕ) : ℝ)⁻¹ * z)
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [liftPairing_update_swap]

private lemma lift_mean {σ : Fin n → Fin q} {E : Fin q → Fin q → ℕ} {g : RegPairing d n}
    (hg : g ∈ compatiblePairings d σ E)
    (hE : IsFeasibleProfile n d q (vertexSpinCount σ) E)
    (F : RegPairing d n → ℝ) :
    prodPermExpect (fun a => d * vertexSpinCount σ a) (fun ω => F (liftPairing σ g ω)) =
      (#(compatiblePairings d σ E) : ℝ)⁻¹ * ∑ m ∈ compatiblePairings d σ E, F m := by
  have h := avg_comp_of_const_fiber (s := univ) (t := compatiblePairings d σ E)
    (f := liftPairing σ g) (c := (∏ p ∈ strictUpperPairs q, (E p.1 p.2)!) *
      ∏ a : Fin q, (E a a)‼)
    (Nat.mul_pos (prod_pos fun _ _ => Nat.factorial_pos _)
      (prod_pos fun _ _ => Nat.doubleFactorial_pos _))
    (fun ω _ => liftPairing_mem hg ω)
    (fun _ hm => card_liftPairing_fiber_general hg hm hE) F
  rw [card_univ] at h
  exact h

/-- Conditional entropy bound for a permutation-invariant profile. The cutoff `B` can be an
arbitrarily small positive multiple of the number of vertices. -/
theorem conditional_switch_entropy {σ : Fin n → Fin q} {E : Fin q → Fin q → ℕ}
    (hE : IsFeasibleProfile n d q (vertexSpinCount σ) E)
    {f : RegPairing d n → ℝ} (hf : ∀ g, SimpleGraph.IsPairing g → 0 < f g)
    (hL : 0 ≤ L) (hB : 0 < B) (hb : ∀ g, SimpleGraph.IsPairing g → ∀ i j,
      |Real.log (f g) - Real.log (f (switchPairing g i j))| ≤ L) :
    let C := compatiblePairings d σ E
    let μ := (#C : ℝ)⁻¹ * ∑ m ∈ C, f m
    ∑ m ∈ C, f m * (Real.log (f m) - Real.log μ) ≤
      ∑ m ∈ C, f m * (q * (B * L + B⁻¹ * switchVariation f m)) := by
  intro C μ
  rcases C.eq_empty_or_nonempty with he | ⟨g, hg⟩
  · rw [he, sum_empty, sum_empty]
  let N := fun a => d * vertexSpinCount σ a
  let A := liftPairing σ g
  have hA (ω) := SimpleGraph.mem_pairingFinset.mp (mem_filter.mp (liftPairing_mem hg ω)).1
  have hU : ∑ ω, f (A ω) * (Real.log (f (A ω)) - Real.log μ) ≤
      ∑ ω, f (A ω) * (q * (B * L + B⁻¹ * switchVariation f (A ω))) := by
    have hμ : prodPermExpect N (fun ω => f (A ω)) = μ := lift_mean hg hE f
    rw [← hμ]
    exact (prod_perm_entropy_bound N (f := fun ω => f (A ω)) (fun ω => hf _ (hA ω))).trans
      (sum_le_sum fun ω _ => lift_cost σ g ω (hf _ (hA ω)) hL hB (hb _ (hA ω)))
  have hp : 0 < (#C : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨g, hg⟩)
  apply le_of_mul_le_mul_left _ (inv_pos.mpr hp)
  rw [← lift_mean hg hE (fun m => f m * (Real.log (f m) - Real.log μ)),
    ← lift_mean hg hE (fun m => f m * (q * (B * L + B⁻¹ * switchVariation f m)))]
  exact mul_le_mul_of_nonneg_left hU (by positivity)

end Papers.arxiv_2610_40510.PottsEntropy
