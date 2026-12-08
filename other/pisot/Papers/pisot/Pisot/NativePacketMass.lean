/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.TileIntegral
public import Papers.pisot.Pisot.NativeCuts
public import Papers.pisot.Pisot.NativeFastPairing
public import Papers.pisot.Pisot.UniformMass

public section

/-!
# Pointwise mass of cut packets

A positive word covers each physical point at most once. The proof is an
exact telescoping sum of half-open tile indicators, not an assumed bound
on a tiling packet. A signed pair of finite packets therefore has whole-tile
mass at most the total number of rows, at every substitution level.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

/-- Indicator of the physical interval occupied by the positioned tile. -/
def tileCover (ℓ : Letter → ℝ) (t : ℝ) (e : PositionedLetter) : ℝ :=
  (tileInterval ℓ e.1 e.2).indicator (fun _ => (1 : ℝ)) t

theorem tileCover_nonneg (ℓ : Letter → ℝ) (t : ℝ) (e : PositionedLetter) :
    0 ≤ tileCover ℓ t e := by
  classical
  by_cases h : t ∈ tileInterval ℓ e.1 e.2 <;> simp [tileCover, h]

theorem edgeScore_vertex_difference (f : Population → ℝ) (u : Population) (w : Word) :
    edgeScore (fun e => f e.1 - f (e.1 + step e.2)) (wordChain u w) =
      f u - f (u + population w) := by
  induction w generalizing u with
  | nil => simp [wordChain, population]
  | cons i w ih =>
    rw [wordChain, edgeScore_add, edgeScore_edge, ih]
    simp only [population, add_assoc]
    abel

theorem tileCover_eq_vertex_difference (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i)
    (t : ℝ) (e : PositionedLetter) :
    tileCover ℓ t e =
      (if physicalHeight ℓ e.1 < t then 1 else 0) -
      (if physicalHeight ℓ (e.1 + step e.2) < t then 1 else 0) := by
  classical
  rw [map_add, physicalHeight_step]
  simp only [tileCover, tileInterval, indicator, mem_Ioc]
  split_ifs <;> simp_all <;> linarith [hℓ e.2]

theorem edgeScore_tileCover_wordChain_le_one
    (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i) (t : ℝ) (u : Population) (w : Word) :
    edgeScore (tileCover ℓ t) (wordChain u w) ≤ 1 := by
  have heq : tileCover ℓ t =
      fun e : PositionedLetter =>
        (if physicalHeight ℓ e.1 < t then (1 : ℝ) else 0) -
        (if physicalHeight ℓ (e.1 + step e.2) < t then 1 else 0) :=
    funext (tileCover_eq_vertex_difference ℓ hℓ t)
  rw [heq, edgeScore_vertex_difference (fun v : Population => if physicalHeight ℓ v < t then
      (1 : ℝ) else 0)]
  split_ifs <;> norm_num

theorem tileMass_eq_edgeScore_of_nonneg (ℓ : Letter → ℝ) (C : Chain) (t : ℝ)
    (hC : ∀ i u, 0 ≤ (C i).coeff u) :
    tileMass ℓ C t = edgeScore (tileCover ℓ t) C := by
  unfold tileMass edgeScore
  simp_rw [letterScore_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro u _
  have hreal : (0 : ℝ) ≤ ((C i).coeff u : ℝ) := by exact_mod_cast hC i u
  rw [abs_of_nonneg hreal]
  rfl

theorem tileMass_sub_le (ℓ : Letter → ℝ) (C D : Chain) (t : ℝ) :
    tileMass ℓ (C - D) t ≤ tileMass ℓ C t + tileMass ℓ D t := by
  classical
  unfold tileMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let s := (C i).coeff.support ∪ (D i).coeff.support
  have expand (A : Laurent) (hA : A.coeff.support ⊆ s) :
      (∑ u ∈ A.coeff.support, |(A.coeff u : ℝ)| * tileCover ℓ t (u,i)) =
      ∑ u ∈ s, |(A.coeff u : ℝ)| * tileCover ℓ t (u,i) :=
    Finsupp.sum_of_support_subset A.coeff hA (fun u c => |(c : ℝ)| * tileCover ℓ t (u,i)) (by simp)
  change (∑ u ∈ ((C - D) i).coeff.support,
      |(((C - D) i).coeff u : ℝ)| * tileCover ℓ t (u,i)) ≤
    (∑ u ∈ (C i).coeff.support, |((C i).coeff u : ℝ)| * tileCover ℓ t (u,i)) +
    (∑ u ∈ (D i).coeff.support, |((D i).coeff u : ℝ)| * tileCover ℓ t (u,i))
  rw [expand ((C - D) i) (by simpa [s] using Finsupp.support_sub (f := (C i).coeff) (g :=
      (D i).coeff)),
    expand (C i) Finset.subset_union_left, expand (D i) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u _
  simpa only [Pi.sub_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      Rat.cast_sub, add_mul] using
    mul_le_mul_of_nonneg_right (abs_sub (((C i).coeff u : ℚ) : ℝ) (((D i).coeff u : ℚ) : ℝ))
      (tileCover_nonneg ℓ t (u,i))

theorem tileMass_packetChain_le (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i)
    (P : List RegisteredSegment) (t : ℝ) :
    tileMass ℓ (packetChain P) t ≤ (P.length : ℝ) := by
  rw [tileMass_eq_edgeScore_of_nonneg ℓ _ t (by
    intro i u
    rw [packetChain_coeff]
    positivity)]
  induction P with
  | nil => simp [packetChain]
  | cons R P ih =>
    change edgeScore (tileCover ℓ t) (wordChain R.start R.word + packetChain P) ≤ _
    rw [edgeScore_add]
    have h := edgeScore_tileCover_wordChain_le_one ℓ hℓ t R.start R.word
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem tileMass_packetCutCycle_le (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i)
    (P Q : List RegisteredSegment) (t : ℝ) :
    tileMass ℓ (packetCutCycle P Q) t ≤ (P.length + Q.length : ℝ) :=
  (tileMass_sub_le ℓ (packetChain P) (packetChain Q) t).trans
    (add_le_add (tileMass_packetChain_le ℓ hℓ P t) (tileMass_packetChain_le ℓ hℓ Q t))

theorem tileMass_inflate_packetCutCycle_le (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 ≤ ℓ i) (P Q : List RegisteredSegment) (n : ℕ) (t : ℝ) :
    tileMass ℓ ((edgeSubstitution σ)^[n] (packetCutCycle P Q)) t ≤
      (P.length + Q.length : ℝ) := by
  rw [packetCutCycle, iterate_edgeSubstitution_sub, inflate_packetChain, inflate_packetChain]
  simpa [inflateSegments, packetCutCycle] using tileMass_packetCutCycle_le ℓ hℓ
    (inflateSegments σ n P) (inflateSegments σ n Q) t

theorem tileMass_eq_zero_of_no_cover (ℓ : Letter → ℝ) (C : Chain) (t : ℝ)
    (h : ∀ u i, (C i).coeff u ≠ 0 → t ∉ tileInterval ℓ u i) :
    tileMass ℓ C t = 0 := by
  unfold tileMass
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro u hu
  have hn := h u i (Finsupp.mem_support_iff.mp hu)
  simp [hn]

/-- Exact residual-tile membership implies the analytic domination bound.
The exceptional set in the premise may include every tile endpoint. -/
theorem ae_tileMass_inflate_packetCutCycle_domination
    (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i)
    (P Q : List RegisteredSegment) (n : ℕ) (E : Set ℝ)
    (hcover : ∀ᵐ t ∂volume, ∀ u i,
      (((edgeSubstitution σ)^[n] (packetCutCycle P Q)) i).coeff u ≠ 0 →
        t ∈ tileInterval ℓ u i → t ∈ E) :
    ∀ᵐ t ∂volume, tileMass ℓ ((edgeSubstitution σ)^[n] (packetCutCycle P Q)) t ≤
      E.indicator (fun _ => (P.length + Q.length : ℝ)) t := by
  filter_upwards [hcover] with t ht
  by_cases hE : t ∈ E
  · simpa [hE] using tileMass_inflate_packetCutCycle_le σ ℓ hℓ P Q n t
  · have hz := tileMass_eq_zero_of_no_cover ℓ _ t
      (fun u i hu hin => hE (ht u i hu hin))
    simp [hz, hE]

end Papers.pisot.Pisot.Native
