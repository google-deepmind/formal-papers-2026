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

public import Papers.quantum_learning_and_measurement.LearnBridgeContourTiles

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Charging the changed covariance against genuine operator products
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

variable {G B C : ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Receiver

variable (R : Receiver ι H G)
variable {P Q : Spectrum ι M} {p : ℕ} {d : ℝ}
  {f g : List (Stamp ι) → ℂ} {l r : List (Stamp ι)}

open QuantumLearning.Stationary.Dual

/-- `variation` is given by `(pair P a b z - pair Q a b z) * R.word (addPair a b z l)`. -/
def variation (P Q : Spectrum ι M) (a b : Slot ι) (l : List (Stamp ι)) (z : Domain) :=
  (pair P a b z - pair Q a b z) * R.word (addPair a b z l)

theorem variation_int (P Q : Spectrum ι M) (a b : Slot ι) (l : List (Stamp ι)) :
    Integrable (R.variation P Q a b l) law := by
  unfold variation
  simp only [sub_mul]
  exact (R.word_tested.integrable P a b l).sub (R.word_tested.integrable Q a b l)

theorem insert_difference (P Q : Spectrum ι M) (a b : Slot ι) (l : List (Stamp ι)) :
    insertPair P a b R.word l - insertPair Q a b R.word l =
      ∫ z, R.variation P Q a b l z ∂law := by
  rw [insertPair,insertPair,← integral_sub (R.word_tested.integrable P a b l)
    (R.word_tested.integrable Q a b l)]
  simp only [integrand,variation,sub_mul]

theorem tile_right (h : P.Close Q p d) (hp : 1 ≤ p) (hd : 0 ≤ d)
    (a : Slot ι) (b : ι) (l : List (Stamp ι)) (i j : ℕ) :
    ‖∫ z in area ∩ (region (stock l) a i ×ˢ region (stock l) (true,b) j),
      R.variation P Q a (true,b) l z‖ ≤ constant p * d := by
  have hf := R.left_test (stock l) a i
  have hg := R.right_test (stock l) (true,b) i j
  refine le_trans (le_of_eq (congrArg norm ?_)) (h.triangle_on hp hd hf hg a.2 b)
  refine setIntegral_congr_fun ((triangle_measurable _ _).inter
    (hf.measurable.prod hg.measurable)) fun z hz => ?_
  rw [variation,addPair,R.factorize l a (true,b) i j hz.2.1 hz.2.2 (earlier_right hz.1 a b)]
  rfl

theorem tile_left (h : P.Close Q p d) (hp : 1 ≤ p) (hd : 0 ≤ d)
    (a : Slot ι) (b : ι) (l : List (Stamp ι)) (i j : ℕ) :
    ‖∫ z in area ∩ (region (stock l) a i ×ˢ region (stock l) (false,b) j),
      R.variation P Q a (false,b) l z‖ ≤ constant p * d := by
  have hf := R.right_test (stock l) a j i
  have hg := R.left_test (stock l) (false,b) j
  rw [← RCLike.norm_conj (K := ℂ),← integral_conj]
  refine le_trans (le_of_eq (congrArg norm ?_)) (h.triangle_on hp hd hf hg a.2 b)
  refine setIntegral_congr_fun ((triangle_measurable _ _).inter
    (hf.measurable.prod hg.measurable)) fun z hz => ?_
  change conj (P.diff Q b a.2 (z.2-z.1) * R.word
    (atTime a z.1 :: atTime (false,b) z.2 :: l)) = _
  rw [R.word_symmetric (List.Perm.swap _ _ _),
    R.factorize l (false,b) a j i hz.2.2 hz.2.1 (earlier_left hz.1 a b),
    map_mul,P.diff_reverse,inner_conj_symm]
  rfl

theorem insert_dual (h : P.Close Q p d) (hp : 1 ≤ p) (hd : 0 ≤ d)
    (a b : Slot ι) (l : List (Stamp ι)) :
    ‖insertPair P a b R.word l - insertPair Q a b R.word l‖ ≤
      ((l.length:ℝ)+2)^2 * (constant p * d) := by
  rw [R.insert_difference]
  have he : (l.length:ℝ)+2 = ((stock l).length:ℝ)+1 := by
    rw [stock_length]
    push_cast
    ring
  rw [he]
  refine tiles_bound (stock l) a b (R.variation_int P Q a b l) ?_
  rcases b with ⟨_|_,b⟩
  · exact R.tile_left h hp hd a b l
  exact R.tile_right h hp hd a b l


end Receiver
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
