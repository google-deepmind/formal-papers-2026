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

public import Papers.quantum_learning_and_measurement.ReceiverFull
public import Papers.quantum_learning_and_measurement.ReceiverFixedFace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Lower quadratics from noisy sensors with a protected coherence
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- `shielded` is given by `decide (0 < H) && decide (t.inputs = template) && t.rows.all (fun e =>
decide (e.suitable H)) && decide (t.weight * totalCost H t.rows ≤ decimals * (scaledCost H)^200)`.
-/
def shielded (H : ℕ) (t : Term) : Bool :=
  decide (0 < H) && decide (t.inputs = template) &&
  t.rows.all (fun e => decide (e.suitable H)) &&
  decide (t.weight * totalCost H t.rows ≤ decimals * (scaledCost H)^200)

/-- `Plane.guarded` is given by `match p.terms with | [t] => shielded p.scale t | _ => false`. -/
def Plane.guarded (p : Plane) :=
  match p.terms with
  | [t] => shielded p.scale t
  | _ => false

theorem calibrated_minor {r q W H T A S : ℝ} (hh : 0 < H) (ht : 0 < T) (ha : 0 < A)
    (hs : 0 ≤ S) (hw : W * T ≤ S * A)
    (h : (r / H) ^ 2 / (T / A) ≤ q) :
    W*r^2 ≤ S*H^2*q := by
  have he : W ≤ S*A/T := (le_div_iff₀ ht).mpr hw
  apply le_trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  apply le_trans _ (mul_le_mul_of_nonneg_left h (mul_nonneg hs (sq_nonneg H)))
  exact le_of_eq (by field_simp)


theorem full_price_bound {H : ℕ} {es : List Entry} (w : Fit)
    (hh : 0 < H) (he : es.map Entry.input = template)
    (hv : es.all (fun e => decide (e.suitable H)) = true) :
    (whole es (probe w) / H)^2 / ((totalCost H es:ℝ) / (scaledCost H:ℝ)^200) ≤ fullPrice w := by
  have hl : es.length = 200 := by rw [← List.length_map (f := Entry.input),he,template_size]
  obtain ⟨A,rfl⟩ := as_family hl
  exact full_square w hh he fun i =>
    of_decide_eq_true (List.all_eq_true.mp hv (A i) (List.mem_ofFn.mpr ⟨i,rfl⟩))

theorem term_protected {H : ℕ} {t : Term} (h : shielded H t = true) (w : Fit) :
    t.form w ≤ ((decimals*H^2:ℕ):ℝ) * fullPrice w := by
  simp only [shielded,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hh,he⟩,hv⟩,hw⟩ := h
  rw [Term.form,Nat.cast_mul,Nat.cast_pow]
  apply calibrated_minor (Nat.cast_pos.mpr hh) (Nat.cast_pos.mpr (cost_pos t.rows hh))
    (pow_pos (Nat.cast_pos.mpr (scaledCost_pos hh)) 200) (Nat.cast_nonneg _)
    _ (full_price_bound w hh he hv)
  exact_mod_cast hw

theorem shielded_under {p : Plane} (h : p.guarded = true) : p.under fullPrice := by
  rcases p with ⟨H,ts⟩
  cases ts with
  | nil => contradiction
  | cons t ts =>
    cases ts with
    | cons => contradiction
    | nil =>
      intro w
      simpa only [quadratic,Plane.unit,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        add_zero] using term_protected (H := H) (t := t) h w

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
