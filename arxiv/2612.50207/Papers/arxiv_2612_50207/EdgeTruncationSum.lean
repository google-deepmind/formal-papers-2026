/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Summing truncated inverse gaps under a local count bound -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open scoped BigOperators

/-- Suppose the number of modes within radius `R` is bounded by
`A n R √R + E` for `h ≤ R ≤ τ`. A weight bounded by both `1/h` and the inverse
positive gap has normalized sum at most `8 A √τ + 3 E/(n h)` on this interval
and all smaller gaps. Modes of gap zero are included. -/
theorem edgeTruncationSum_le {ι : Type*} (s : Finset ι) (d f : ι → ℝ)
    {n : ℕ} (hn : 0 < n) {A E h τ : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hh : 0 < h) (hhτ : h ≤ τ) (hcap : ∀ i ∈ s, f i ≤ 1/h)
    (hinv : ∀ i ∈ s, 0 < d i → f i ≤ 1/d i)
    (hcount : ∀ R, h ≤ R → R ≤ τ →
      ((s.filter (fun i ↦ d i ≤ R)).card : ℝ) ≤ A*n*(R*Real.sqrt R)+E) :
    (∑ i ∈ s.filter (fun i ↦ d i ≤ τ), f i)/n ≤ 8*A*Real.sqrt τ + 3*E/(n*h) := by
  classical
  let S (r : ℝ) := s.filter (fun i ↦ d i ≤ r)
  let L (r : ℝ) := ∑ i ∈ S r, f i
  let a := A*(n : ℝ)
  have ha : 0 ≤ a := mul_nonneg hA (Nat.cast_nonneg _)
  have base (r : ℝ) (hr : h ≤ r) (hrτ : r ≤ τ) (hr₄ : r ≤ 4*h) :
      L r + 2*E/r ≤ 8*a*Real.sqrt r + 3*E/h := by
    have hsum : L r ≤ (a*(r*Real.sqrt r)+E)/h := calc
      L r ≤ ∑ _i ∈ S r, (1/h) :=
        Finset.sum_le_sum fun i hi ↦ hcap i (Finset.mem_filter.mp hi).1
      _ = ((S r).card : ℝ)/h := by rw [Finset.sum_const,nsmul_eq_mul]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (hcount r hr hrτ) hh.le
    have hmain : a*(r*Real.sqrt r)/h ≤ 4*a*Real.sqrt r := by
      apply (div_le_iff₀ hh).mpr
      linarith only [mul_le_mul_of_nonneg_right hr₄ (mul_nonneg ha (Real.sqrt_nonneg r))]
    have herr := div_le_div_of_nonneg_left hE hh hr
    rw [add_div] at hsum
    simp only [div_eq_mul_inv] at hsum hmain herr ⊢
    linarith only [hsum,hmain,herr,mul_nonneg ha (Real.sqrt_nonneg r)]
  -- On the shell r/4 < d ≤ r each weight is at most 4/r.
  have shell (r : ℝ) (hr : h ≤ r) (hrτ : r ≤ τ) :
      L r ≤ L (r/4) + 4*a*Real.sqrt r + 4*E/r := by
    have hr₀ := hh.trans_le hr
    have inner : (S r).filter (fun i ↦ d i ≤ r/4) = S (r/4) := by
      ext i
      simp only [S,Finset.mem_filter]
      exact ⟨fun m ↦ ⟨m.1.1,m.2⟩, fun m ↦ ⟨⟨m.1,m.2.trans (by linarith)⟩,m.2⟩⟩
    calc
      L r ≤ ∑ i ∈ S r, ((if d i ≤ r/4 then f i else 0) + 4/r) := by
        apply Finset.sum_le_sum
        intro i hi
        split_ifs with hlow
        · exact le_add_of_nonneg_right (by positivity)
        · rw [zero_add]
          have hdi : r/4 < d i := lt_of_not_ge hlow
          have hpos : 0 < d i := (div_pos hr₀ (by norm_num : (0:ℝ)<4)).trans hdi
          apply (hinv i (Finset.mem_filter.mp hi).1 hpos).trans
          apply (div_le_div_iff₀ hpos hr₀).mpr
          linarith only [hdi]
      _ = L (r/4) + ((S r).card : ℝ)*(4/r) := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter,inner,Finset.sum_const,nsmul_eq_mul]
      _ ≤ L (r/4) + (a*(r*Real.sqrt r)+E)*(4/r) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (hcount r hr hrτ) (by positivity))
      _ = _ := by field_simp [hr₀.ne']; ring
  -- The additional term 2E/r accounts for the count errors across successive shells.
  have bound (N : ℕ) : ∀ r : ℝ, h ≤ r → r ≤ τ → r ≤ 4^N*h →
      L r + 2*E/r ≤ 8*a*Real.sqrt r + 3*E/h := by
    induction N with
    | zero =>
      intro r hr hrτ hR
      simp only [pow_zero,one_mul] at hR
      exact base r hr hrτ (by linarith)
    | succ N ih =>
      intro r hr hrτ hR
      by_cases small : r ≤ 4*h
      · exact base r hr hrτ small
      · have hr₀ := hh.trans_le hr
        have h₁ : h ≤ r/4 := by linarith
        have h₂ : r/4 ≤ r := by linarith
        have h₃ : r/4 ≤ 4^N*h := by rw [pow_succ] at hR; linarith only [hR]
        have hrec := ih (r/4) h₁ (h₂.trans hrτ) h₃
        rw [Real.sqrt_div hr₀.le,show Real.sqrt 4 = 2 by norm_num,
          show 2*E/(r/4) = 8*E/r by ring] at hrec
        have houter := shell r hr hrτ
        have herr := div_nonneg hE hr₀.le
        simp only [div_eq_mul_inv] at hrec houter herr ⊢
        norm_num at hrec houter
        linarith only [hrec,houter,herr]
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (τ/h) (by norm_num : (1:ℝ)<4)
  have hτ₀ := hh.trans_le hhτ
  have htotal := bound N τ hhτ le_rfl ((div_lt_iff₀ hh).mp hN).le
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (div_le_iff₀ hn₀).mpr
  calc
    L τ ≤ 8*a*Real.sqrt τ + 3*E/h :=
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) hE) hτ₀.le)).trans htotal
    _ = _ := by dsimp only [a]; field_simp [hn₀.ne',hh.ne']

end Papers.arxiv_2612_50207
