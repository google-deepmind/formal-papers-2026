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

public import Papers.quantum_learning_and_measurement.ResetBridgeSensitive

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite reset families and Euclidean path costs
-/
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

open Archive

/-- Fields of `Schedules` for finite reset families and Euclidean path costs: `nonempty`, `total`,
`positive`. -/
structure Schedules (M : ℕ) (L : Set (List ℕ)) : Prop where
  /-- `Schedules.nonempty` has type `L.Nonempty`. -/
  nonempty : L.Nonempty
  /-- `Schedules.total` has type `∀ l ∈ L, l.sum = M`. -/
  total : ∀ l ∈ L, l.sum = M
  /-- `Schedules.positive` has type `∀ l ∈ L, ∀ i ∈ l, 0 < i`. -/
  positive : ∀ l ∈ L, ∀ i ∈ l, 0 < i

variable {M : ℕ} {L : Set (List ℕ)} {l : List ℕ} {b : ℕ → ℝ}

lemma Schedules.le (hl : Schedules M L) (h : l ∈ L) {i : ℕ} (hi : i ∈ l) : i ≤ M := by
  rw [← hl.total l h]
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ hi

theorem Schedules.finite (hl : Schedules M L) : L.Finite := by
  let emit : (Σ k : Fin (M+1), Fin k.val → Fin (M+1)) → List ℕ :=
    fun p => List.ofFn (fun i => (p.2 i).val)
  apply (Set.finite_range emit).subset
  intro l h
  have hk : l.length ≤ M := (l.length_le_sum_of_one_le (hl.positive l h)).trans_eq (hl.total l h)
  let k : Fin (M+1) := ⟨l.length,Nat.lt_succ_of_le hk⟩
  let f : Fin l.length → Fin (M+1) := fun i =>
    ⟨l.get i,Nat.lt_succ_of_le (hl.le h (List.mem_iff_get.mpr ⟨i,rfl⟩))⟩
  exact ⟨⟨k,f⟩,List.ofFn_get l⟩

/-- `pathNorm` is given by `Real.sqrt (squaredSum b l)`. -/
def pathNorm (b : ℕ → ℝ) (l : List ℕ) := Real.sqrt (squaredSum b l)

/-- `familyNorm` is given by `sSup (pathNorm b '' L)`. -/
def familyNorm (L : Set (List ℕ)) (b : ℕ → ℝ) := sSup (pathNorm b '' L)

lemma path_nonneg (b : ℕ → ℝ) (l : List ℕ) : 0 ≤ pathNorm b l := Real.sqrt_nonneg _

lemma path_sq (b : ℕ → ℝ) (l : List ℕ) : (pathNorm b l)^2 = squaredSum b l :=
  Real.sq_sqrt (squaredSum_nonneg b l)

lemma path_index (b : ℕ → ℝ) (l : List ℕ) :
    squaredSum b l = ∑ i : Fin l.length, (b (l.get i))^2 := by
  unfold squaredSum
  conv_lhs => rw [← List.ofFn_get l,List.map_ofFn,List.sum_ofFn]
  rfl

lemma family_greatest (hl : Schedules M L) (b : ℕ → ℝ) :
    IsGreatest (pathNorm b '' L) (familyNorm L b) := by
  let hn := hl.finite.toFinset
  have hh : hn.Nonempty := by
    obtain ⟨l,h⟩ := hl.nonempty
    exact ⟨l,hl.finite.mem_toFinset.mpr h⟩
  obtain ⟨l,h,hmax⟩ := hn.exists_max_image (pathNorm b) hh
  have hg : IsGreatest (pathNorm b '' L) (pathNorm b l) := by
    refine ⟨⟨l,hl.finite.mem_toFinset.mp h,rfl⟩,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hmax _ (hl.finite.mem_toFinset.mpr ht)
  rwa [familyNorm,hg.csSup_eq]

lemma family_nonneg (hl : Schedules M L) (b : ℕ → ℝ) : 0 ≤ familyNorm L b := by
  obtain ⟨l,_,he⟩ := (family_greatest hl b).1
  exact (path_nonneg _ _).trans_eq he

lemma path_le (hl : Schedules M L) (h : l ∈ L) (b : ℕ → ℝ) :
    pathNorm b l ≤ familyNorm L b :=
  (family_greatest hl b).2 ⟨l,h,rfl⟩

lemma member_le_path (b : ℕ → ℝ) {i : ℕ} (hi : i ∈ l) : b i ≤ pathNorm b l := by
  apply Real.le_sqrt_of_sq_le
  apply List.single_le_sum
  · intro a ha
    obtain ⟨j,_,rfl⟩ := List.exists_of_mem_map ha
    exact sq_nonneg _
  · exact List.mem_map_of_mem hi

lemma path_mono {c : ℕ → ℝ} (hn : ∀ i ∈ l, 0 ≤ b i) (h : ∀ i ∈ l, b i ≤ c i) :
    pathNorm b l ≤ pathNorm c l :=
  Real.sqrt_le_sqrt (List.sum_le_sum fun _ hi => pow_le_pow_left₀ (hn _ hi) (h _ hi) 2)

lemma path_scale (b : ℕ → ℝ) (l : List ℕ) {c : ℝ} (hc : 0 ≤ c) :
    pathNorm (fun i => c * b i) l = c * pathNorm b l := by
  rw [pathNorm,pathNorm,path_index,path_index]
  simp only [mul_pow,← Finset.mul_sum,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc]

theorem path_triangle (b c : ℕ → ℝ) (l : List ℕ) :
    pathNorm (fun i => b i + c i) l ≤ pathNorm b l + pathNorm c l := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => b (l.get i)) (fun i => c (l.get i))
  rw [← path_index,← path_index] at h
  have h' := Real.le_sqrt_of_sq_le h
  rw [Real.sqrt_mul (squaredSum_nonneg b l)] at h'
  have hh : squaredSum (fun i => b i + c i) l =
      squaredSum b l + 2 * (∑ i : Fin l.length, b (l.get i) * c (l.get i)) + squaredSum c l := by
    rw [path_index,path_index,path_index,Finset.mul_sum,← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  change _ ≤ pathNorm b l * pathNorm c l at h'
  apply le_of_sq_le_sq _ (add_nonneg (path_nonneg b l) (path_nonneg c l))
  rw [path_sq,hh]
  linarith only [h',path_sq b l,path_sq c l]

lemma path_root (l : List ℕ) : pathNorm (fun i => Real.sqrt i) l = Real.sqrt (l.sum:ℝ) := by
  rw [pathNorm]
  congr 1
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [squaredSum_cons,Real.sq_sqrt (Nat.cast_nonneg _),ih,List.sum_cons,Nat.cast_add]

lemma path_lengths (l : List ℕ) : pathNorm (fun i => (i:ℝ)) l ≤ l.sum := by
  have h : squaredSum (fun i => (i:ℝ)) l ≤ (l.sum:ℝ)^2 := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [squaredSum_cons,List.sum_cons,Nat.cast_add]
      linarith only [ih,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg (α := ℝ) l.sum)]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,h⟩

end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
