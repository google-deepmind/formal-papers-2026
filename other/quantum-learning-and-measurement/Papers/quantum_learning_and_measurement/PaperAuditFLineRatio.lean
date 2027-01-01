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

public import Papers.quantum_learning_and_measurement.PaperAuditFLineSearch

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A strict cost separation below the first moment

The unknown-frequency lower bound applies even to unrestricted finite
adaptive laboratory plans. At the same confidence one batch suffices
if the positive frequency is specified. The ratio diverges.
-/

open Filter Topology
noncomputable section
namespace QuantumLearning.Stationary.Lines.Known

open Bands Spectrum Wick Wick.Readout Calibration ProductTest Info Packing
open Operational (clean)

variable {ι : Type} [Fintype ι]
  {M s G p q ε : ℝ} {m : ℤ} {N r : ℕ}
  {i : ι} {T : Tuning M G}

/-- The proper fit is also a plan with unrestricted output type. -/
theorem specified (T : Tuning M G) (i : ι) (hM : 0 ≤ M) (s : ℝ) (hm : 0 < m)
    (hN : 0 < N) (he : 0 < ε) (hsize : (constant T) ^ 2 ≤ (1 - p) * ε ^ 2 * N) :
    Succeeds (model (M := M) (s := s) (m := m) i) G ε p 1 N := by
  obtain ⟨K,hK,hp⟩ := known_line T i hM s hm hN he hsize
  let D := model (M := M) (s := s) (m := m) i
  let a := fun z b => Lab.accepted G ε (D z) (D b)
  have hf := (hK.observe a).restrict (T := Lab.BitTrial (Lab.receiver G D) clean) id
    (fun _ _ _ h => h.larger)
  exact ⟨_,.bits (hf.changeOutput (fun z => Lab.accepted G ε (D z)) D (fun _ _ => rfl)),hp⟩

/-- The two-batch strategy for the whole moment class restricts to
the line family. It certifies an upper bound with the same metric. -/
theorem unknown_upper (i : ι) (hM : 0 ≤ M) (hG : 0 < G) (hs : 0 < s) (hp : p < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ N : ℕ, (N:ℝ) ≤ C * price s ε ∧
      Succeeds (family (M := M) (s := s) i) G ε p 2 N := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨C,hc,hu⟩ := Dark.two_batches ι hM hG hs (sub_pos.mpr hp)
  refine ⟨C,hc,?_⟩
  filter_upwards [hu] with ε hU
  obtain ⟨N,hN,K,hK,hp⟩ := hU clean rfl
  let D := family (M := M) (s := s) i
  let a (z : Unknown M s) (Q : Model ι M s) := Lab.accepted G ε (D z) Q.val
  have hf := (hK.observe a).restrict (T := Lab.BitTrial (Lab.receiver G D) clean) D
    (fun _ _ _ h => (Lab.BitTrial.hardware D h).larger)
  refine ⟨N,by simpa only [clean,one_mul] using hN,_,.bits
    (hf.changeOutput (fun z => Lab.accepted G ε (D z)) Subtype.val (fun _ _ => rfl)),?_⟩
  intro z
  let b := fun Q : Model ι M s => Dark.mark (ε < During.distance G (D z) Q.val)
  have hc : K (D z) (a z) + K (D z) b = 1 := by
    refine hK.complement (a z) b ?_ _
    intro Q
    simp only [a,b,Lab.accepted_eq,Operational.accepted,Dark.mark]
    split_ifs <;> grind
  have hh : K (D z) b ≤ 1-p := hp _ (spike_moment i z.val.property)
  change p ≤ K (D z) (a z)
  linarith only [hh,hc]

private theorem repetitions (C : ℝ) (hp : p < 1) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ N : ℕ, 0 < N ∧ C^2 ≤ (1-p)*ε^2*N ∧ N*ε^2 ≤ C^2/(1-p)+2 := by
  let Z := C^2 / (1-p)
  have hZ : 0 ≤ Z := div_nonneg (sq_nonneg _) (sub_nonneg.mpr hp.le)
  have ha := div_nonneg hZ (sq_nonneg ε)
  let k := ⌈Z / ε^2⌉₊
  have h₁ : Z ≤ k * ε^2 := (div_le_iff₀ (sq_pos_of_pos he)).mp (Nat.le_ceil _)
  have h₂ : k * ε^2 < Z + ε^2 := by
    have hk := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one ha) (sq_pos_of_pos he)
    rwa [add_mul,one_mul,div_mul_cancel₀ _ (sq_pos_of_pos he).ne'] at hk
  refine ⟨k+1,Nat.succ_pos _,?_,?_⟩
  · have h₃ := (div_le_iff₀ (sub_pos.mpr hp)).mp h₁
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [h₃,mul_nonneg (sub_nonneg.mpr hp.le) (sq_nonneg ε)]
  rw [Nat.cast_add,Nat.cast_one]
  change _ ≤ Z + 2
  nlinarith only [h₂,he',he]

private theorem excess (hs : 0 < s) (hs' : s < 1) (B : ℝ) (hb : 0 ≤ B) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), B < extent s ε / ε * ε^2 := by
  have ht : 0 < (s⁻¹-1)⁻¹ := inv_pos.mpr (sub_pos.mpr ((one_lt_inv₀ hs).mpr hs'))
  filter_upwards [extent_large ht (show 0 < B+1 by positivity),self_mem_nhdsWithin] with ε h he
  have he' : 0 < ε := he
  have hh : extent (s⁻¹-1)⁻¹ ε = extent s ε / ε * ε^2 := by
    rw [extent,extent,inv_inv,show -(s⁻¹-1) = -s⁻¹+1 by ring,Real.rpow_add_one he'.ne']
    field_simp
  exact (lt_of_lt_of_le (by linarith : B < B+1) h).trans_eq hh

/-- Below the first moment, revealing the location saves an arbitrarily
large factor in preparations. The number of preparations in the known
case can be chosen independently of the location. -/
theorem search_penalty (i : ι) (hM : 0 < M) (hG : 0 < G) (hs : 0 < s) (hs' : s < 1)
    (hp : 1 / 2 < p) (hp' : p < 1) (W : ℝ) (hw : 0 < W) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ N : ℕ, 0 < N ∧
      (∀ m : ℤ, 0 < m → Succeeds (model (M := M) (s := s) (m := m) i) G ε p 1 N) ∧
      ∀ r L : ℕ, Succeeds (family (M := M) (s := s) i) G ε p r L → W*N < L := by
  let T := Tuning.fixed M hG
  obtain ⟨q,hq,hq'⟩ := exists_between hp
  let B := (constant T)^2/(1-p)+2
  have hb : 0 ≤ B := by unfold B; have := sub_pos.mpr hp'; positivity
  have hd := searchCost_nonneg T s q
  filter_upwards [packing_exists T hM hs,excess hs hs' (searchCost T s q * W * B)
    (by positivity)] with ε h hl
  obtain ⟨k,hk⟩ := h
  obtain ⟨N,hn,h₁,h₂⟩ := repetitions (constant T) hp' hk.accuracy hk.small
  refine ⟨N,hn,fun m hm => specified T i hM.le s hm hn hk.accuracy h₁,?_⟩
  intro r L hL
  by_contra! hbad
  have hx := mul_le_mul_of_nonneg_right ((scan_lower hk hq hq' hL).trans
    (mul_le_mul_of_nonneg_left hbad hd)) (sq_nonneg ε)
  have hy := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hd hw.le)
  change _ ≤ searchCost T s q * W * B at hy
  linarith only [hl,hx,hy]


end QuantumLearning.Stationary.Lines.Known
end

end Papers.quantum_learning_and_measurement
