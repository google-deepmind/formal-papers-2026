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

public import Papers.quantum_learning_and_measurement.KerrExterior

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Inverting a quadrature in the interior of its regular domain
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology

variable {f : ℝ → ℝ} {s : Set ℝ} {x v : ℝ}

theorem invert_value (h : StrictMonoOn f s) (hx : x ∈ s) :
    Function.invFunOn f s (f x) = x := by
  obtain ⟨hy,he⟩ := Function.invFunOn_pos (show ∃ a ∈ s, f a = f x from ⟨x,hx,rfl⟩)
  exact h.injOn hy hx he

theorem local_image (hc : ContinuousOn f s) (h : StrictMonoOn f s) (hx : s ∈ 𝓝 x) :
    ∀ᶠ t in 𝓝 (f x), ∃ y ∈ s, f y = t := by
  obtain ⟨l,u,hx',hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hx
  obtain ⟨a,hla,hax⟩ := exists_between hx'.1
  obtain ⟨b,hxb,hbu⟩ := exists_between hx'.2
  have h₁ : Icc a b ⊆ s := fun z hz =>
    hsub ⟨hla.trans_le hz.1,hz.2.trans_lt hbu⟩
  have hm := hsub hx'
  have ha := h (h₁ (left_mem_Icc.mpr (hax.trans hxb).le)) hm hax
  have hb := h hm (h₁ (right_mem_Icc.mpr (hax.trans hxb).le)) hxb
  filter_upwards [Icc_mem_nhds ha hb] with t ht
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc (hax.trans hxb).le (hc.mono h₁) ht
  exact ⟨y,h₁ hy,he⟩

theorem invert_rate (hc : ContinuousOn f s) (h : StrictMonoOn f s) (hx : s ∈ 𝓝 x)
    (hd : HasDerivAt f v x) (hv : v ≠ 0) :
    HasDerivAt (Function.invFunOn f s) v⁻¹ (f x) := by
  have hs := mem_of_mem_nhds hx
  have hi := local_image hc h hx
  have hg : ContinuousAt (Function.invFunOn f s) (f x) := by
    rw [ContinuousAt,invert_value h hs]
    intro U hU
    obtain ⟨l,u,hx',hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hU hx)
    obtain ⟨a,hla,hax⟩ := exists_between hx'.1
    obtain ⟨b,hxb,hbu⟩ := exists_between hx'.2
    have ah := (hsub (show a ∈ Ioo l u from ⟨hla,hax.trans hx'.2⟩)).2
    have bh := (hsub (show b ∈ Ioo l u from ⟨hx'.1.trans hxb,hbu⟩)).2
    rw [Filter.mem_map]
    filter_upwards [hi,Ioo_mem_nhds (h ah hs hax) (h hs bh hxb)] with t ht h'
    obtain ⟨hts,he⟩ := Function.invFunOn_pos ht
    rw [← he] at h'
    exact (hsub ⟨hla.trans ((h.lt_iff_lt ah hts).mp h'.1),
      ((h.lt_iff_lt hts bh).mp h'.2).trans hbu⟩).1
  exact HasDerivAt.of_local_left_inverse hg (by rw [invert_value h hs]; exact hd)
    hv (hi.mono fun _ ht => Function.invFunOn_eq ht)

end QuantumLearning.Tidal.Flow


end

end Papers.quantum_learning_and_measurement
