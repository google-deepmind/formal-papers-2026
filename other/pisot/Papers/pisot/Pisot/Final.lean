/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.Target
public import Papers.pisot.Pisot.CycleComparisonNorm
public import Papers.pisot.Pisot.Semantics.IndependentPisot

import Papers.pisot.Pisot.FullConjecture
import Papers.pisot.Pisot.Semantics.IndependentBridge
import Papers.pisot.Pisot.NativeFiniteComparisonGeneral
import Papers.pisot.Pisot.NativeIndependent
import Papers.pisot.Pisot.General.UnaryWords
import Papers.pisot.Pisot.SpectralMinimal

public section

/-!
# 书面定理与形式证明的读者入口

导入原生证明与独立半开条带的形式化对应。
最后的证书同时给出含非空性的书面全称定理及独立半开条带目标。
-/

noncomputable section
namespace Papers.pisot.Pisot.Concordance

open Papers.pisot.Pisot.Native MeasureTheory

/-- §1–2. 同一替换、固定非零闭链与任意闭链的全层统一比较。 -/
theorem section2_cycle_comparison {alphabetCard : ℕ} [AlphabetSize alphabetCard]
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hP : IsIrreduciblePisot σ β) (hℓ : IsPerronLength σ β ℓ) :
    CycleNormComparison σ := by
  intro C D hne hC hD
  have hs : Fintype.card Letter - 1 + 1 = Fintype.card Letter := by
    have hp : 0 < Fintype.card Letter := Fintype.card_pos
    omega
  exact native_cycle_comparison_from_finite_independence σ β ℓ hP hℓ
    (Fintype.card Letter - 1) hs C D hC hD
    (native_initial_iterates_fraction_independent σ β ℓ hP hℓ C hne)

/-- §1 与总合成。将实际证明展开到原商空间及任意 Perron 长度。 -/
theorem written_native_goal : NativePisotConjecture :=
  native_irreducible_pisot

/-- 独立输入、双向序列、逐时间的真实条带运动及谱目标。 -/
theorem written_strip_goal : Papers.pisot.Pisot.Independent.Target :=
  Papers.pisot.Pisot.Independent.Bridge.independent_target

/-- 全字母表非空性。一个字母给出合法常序列，多个字母取居中超词的极限。 -/
theorem written_subshift_nonempty {alphabetCard : ℕ} [AlphabetSize alphabetCard]
    (σ : Substitution) (β : ℝ)
    (hprim : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) : Nonempty (Subshift σ) := by
  by_cases hcard : alphabetCard = 1
  · let _ : Subsingleton Letter := by
      change Subsingleton (Fin alphabetCard)
      rw [hcard]
      infer_instance
    have hg : 2 ≤ (σ 0).length := by
      have hb := hP.2.1
      rw [unary_expansion_eq_length σ β hP] at hb
      exact_mod_cast hb
    exact unary_legal_row σ hg
  · let _ : Nat.AtLeastTwo alphabetCard := ⟨by
      have hpos : 0 < alphabetCard := AlphabetSize.pos
      omega⟩
    exact subshift_nonempty_of_primitive σ hprim

/-- 书面主定理中的有限非空字母表、所有 Perron 长度及非空的合法移位。 -/
@[expose] def WrittenConjecture : Prop :=
  ∀ {alphabetCard : ℕ} [AlphabetSize alphabetCard] (σ : Substitution) (β : ℝ), IsPrimitive σ →
      IsIrreduciblePisot σ β →
    Nonempty (Subshift σ) ∧ SymbolicPurePoint σ ∧ (∃ ℓ, IsPerronLength σ β ℓ) ∧
      ∀ ℓ, IsPerronLength σ β ℓ → TilingPurePoint σ ℓ

theorem written_complete_goal : WrittenConjecture := by
  intro alphabetCard hAlphabet σ β hprim hP
  exact ⟨written_subshift_nonempty σ β hprim hP, written_native_goal σ β hprim hP⟩

theorem final_certificate : WrittenConjecture ∧ Papers.pisot.Pisot.Independent.Target :=
  ⟨written_complete_goal, written_strip_goal⟩

end Papers.pisot.Pisot.Concordance
