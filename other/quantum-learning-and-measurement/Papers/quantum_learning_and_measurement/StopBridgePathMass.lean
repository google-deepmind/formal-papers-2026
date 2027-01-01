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

public import Papers.quantum_learning_and_measurement.StopBridgeQuality

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}
variable {P : Matrix b a ℂ} {W : ι → Matrix b a ℂ} {G : Mat ι}
variable [Nonempty a] {budget : ℕ} {K : Paths n a b ω m} {Z : ι → Mat n}

omit [DecidableEq ω] [DecidableEq b]

theorem normalized_paths (hk : Runs n b budget K) :
    ∑ h, ‖normalize (K (fun _ => 1) h)‖ ^ 2 = 1 := by
  simp only [normalize_norm,← Finset.sum_div,← Complex.re_sum,hs_sum_square,hk.nominal,
    Matrix.trace_one,Complex.natCast_re]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

omit [DecidableEq ι] in
theorem normalized_queries (hk : Runs n b budget K)
    (hz : ∑ i, (Z i)ᴴ * Z i = (Fintype.card ι : ℂ) • (1 : Mat n)) (j : Fin m) :
    ∑ i, ∑ h, ‖normalize (K (place j (Z i)) h)‖ ^ 2 = (Fintype.card ι : ℝ) := by
  have hn : (Fintype.card a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [normalize_norm,← Finset.sum_div,← Complex.re_sum,hk.energy hz j,
    Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,
    mul_div_cancel_right₀ _ hn]

omit [DecidableEq ι] in
theorem accumulated_error (hq : Score.Reference (normalize P) (normalize ∘ W))
    (hk : Runs n b budget K) (Z : ι → Mat n) (j : Fin m) (hj : j.val + 1 < m) :
    Score.mass (normalize P) (normalize ∘ K (fun _ => 1)) * deficit P W budget ≤
      1 - Score.mass (normalize P) (normalize ∘ K (fun _ => 1)) +
        Score.loss (normalize P) (normalize ∘ W) (normalize ∘ K (fun _ => 1))
          (fun i h => normalize (K (place j (Z i)) h)) := by
  let B := K (fun _ => 1)
  let Y := fun i => K (place j (Z i))
  have hr (h : ω) : (pack (B h) (fun i => Y i h)).rank ≤ budget := by
    obtain ⟨d,_,hd,hf⟩ := hk.cut Z j hj h
    exact hf.rank.trans hd
  rw [← Score.mass_complement hq.unit (show ∑ h, ‖(normalize ∘ B) h‖ ^ 2 = 1 from
    normalized_paths hk),Score.loss,Finset.sum_comm,
    ← Finset.sum_add_distrib,Score.mass,Finset.sum_mul]
  exact sum_le_sum (fun h _ => cut_error P (B h) W (fun i => Y i h) _ (hr h))

theorem path_bound [Nonempty ι] (hq : Quality P W G)
    (hk : Runs n b budget K)
    (hz : ∑ i, (Z i)ᴴ * Z i = (Fintype.card ι : ℂ) • (1 : Mat n)) :
    statistic P W (fun i => ∑ j, outputD (K (fun _ => 1)) (K (place j (Z i)))) ≤
      Score.cap m (Fintype.card ι) (evaluation P P (output (K (fun _ => 1))))
        (deficit P W budget) := by
  rw [statistic_sum P W _ (fun j i => K (place j (Z i))),eval_nominal]
  exact hq.normalized.accumulate hk.positive (normalized_paths hk)
    (normalized_queries hk hz) (accumulated_error hq.normalized hk Z)

end Phase.EchoMemory.Probes
end

end Papers.quantum_learning_and_measurement
