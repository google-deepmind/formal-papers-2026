/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, Five Squarings for an Extremal Odd Polynomial (30 December 2026).
Manuscript at paper/main.pdf and original Lean proofs in lean/ at
https://github.com/SamPetkov/five-squarings/tree/b007e0d46c197516ddde971f2c13095fcb154434
Manuscript licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Proofs adapted from the author's Apache-2.0 companion. Changes include
imports, module boundaries, namespace, helper visibility and numerical formatting.
-/

public import Papers.other_five_squarings.Paper46Arithmetic
public import Papers.other_five_squarings.Paper46Rows
public import Papers.other_five_squarings.Paper46JacobianFirst
public import Papers.other_five_squarings.Paper46JacobianLast

namespace Papers.other_five_squarings

@[expose] public section

/-!
The dyadic interval Jacobian and its 33 preconditioned row bounds.
Every table entry and both partial sums for each row are checked here.
The Jacobian rows are imported from the two table modules.
-/

namespace Paper46Defect

open Paper46Bridge Paper46Scalar

private theorem eq_of_ends (u v : DyadicIV) (h : u.lo = v.lo ∧ u.hi = v.hi) : u = v := by
  cases u
  cases v
  exact congrArg₂ DyadicIV.mk h.1 h.2

private def accum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => accum f k + f k

private theorem accum_eq (f : ℕ → ℤ) (n : ℕ) :
    accum f n = ∑ j : Fin n, f j.val := by
  induction n with
  | zero => rw [accum, Fin.sum_univ_zero]
  | succ n ih =>
    rw [accum, ih]
    exact (Fin.sum_univ_castSucc (fun j : Fin (n + 1) => f j.val)).symm

private def sum33 (f : Fin 33 → ℤ) : ℤ := accum (fun i => f (Fin.ofNat 33 i)) 33

private theorem sum33_eq (f : Fin 33 → ℤ) : sum33 f = ∑ i, f i := by
  rw [sum33, accum_eq]
  simp only [Fin.ofNat_val_eq_self]

private def dot (w : Fin 33 → ℤ) (u : Fin 33 → DyadicIV) : DyadicIV :=
  ⟨sum33 (fun j => (DyadicIV.scaleInt (u j) (w j)).lo),
   sum33 (fun j => (DyadicIV.scaleInt (u j) (w j)).hi)⟩

private theorem dot_eq (w : Fin 33 → ℤ) (u : Fin 33 → DyadicIV) : dot w u = dotBox w u := by
  rw [dot, dotBox, sum33_eq, sum33_eq]

private theorem row_eq (u v : Fin 33 → DyadicIV)
    (h : ∀ j, (u j).lo = (v j).lo ∧ (u j).hi = (v j).hi) : u = v :=
  funext fun j => eq_of_ends (u j) (v j) (h j)

/-- The outward-rounded Jacobian on the full witness cube. -/
def jacobianValues : Fin 33 → Fin 33 → DyadicIV :=
  ![jacRow00, jacRow01, jacRow02, jacRow03, jacRow04, jacRow05, jacRow06, jacRow07,
    jacRow08, jacRow09, jacRow10, jacRow11, jacRow12, jacRow13, jacRow14, jacRow15,
    jacRow16, jacRow17, jacRow18, jacRow19, jacRow20, jacRow21, jacRow22, jacRow23,
    jacRow24, jacRow25, jacRow26, jacRow27, jacRow28, jacRow29, jacRow30, jacRow31,
    jacRow32]

private theorem jac00 :
    jacobianBox D scaledCenter radiusNum 0 = jacobianValues 0 := by
  apply row_eq
  decide +kernel

private theorem jac01 :
    jacobianBox D scaledCenter radiusNum 1 = jacobianValues 1 := by
  apply row_eq
  decide +kernel

private theorem jac02 :
    jacobianBox D scaledCenter radiusNum 2 = jacobianValues 2 := by
  apply row_eq
  decide +kernel

private theorem jac03 :
    jacobianBox D scaledCenter radiusNum 3 = jacobianValues 3 := by
  apply row_eq
  decide +kernel

private theorem jac04 :
    jacobianBox D scaledCenter radiusNum 4 = jacobianValues 4 := by
  apply row_eq
  decide +kernel

private theorem jac05 :
    jacobianBox D scaledCenter radiusNum 5 = jacobianValues 5 := by
  apply row_eq
  decide +kernel

private theorem jac06 :
    jacobianBox D scaledCenter radiusNum 6 = jacobianValues 6 := by
  apply row_eq
  decide +kernel

private theorem jac07 :
    jacobianBox D scaledCenter radiusNum 7 = jacobianValues 7 := by
  apply row_eq
  decide +kernel

private theorem jac08 :
    jacobianBox D scaledCenter radiusNum 8 = jacobianValues 8 := by
  apply row_eq
  decide +kernel

private theorem jac09 :
    jacobianBox D scaledCenter radiusNum 9 = jacobianValues 9 := by
  apply row_eq
  decide +kernel

private theorem jac10 :
    jacobianBox D scaledCenter radiusNum 10 = jacobianValues 10 := by
  apply row_eq
  decide +kernel

private theorem jac11 :
    jacobianBox D scaledCenter radiusNum 11 = jacobianValues 11 := by
  apply row_eq
  decide +kernel

private theorem jac12 :
    jacobianBox D scaledCenter radiusNum 12 = jacobianValues 12 := by
  apply row_eq
  decide +kernel

private theorem jac13 :
    jacobianBox D scaledCenter radiusNum 13 = jacobianValues 13 := by
  apply row_eq
  decide +kernel

private theorem jac14 :
    jacobianBox D scaledCenter radiusNum 14 = jacobianValues 14 := by
  apply row_eq
  decide +kernel

private theorem jac15 :
    jacobianBox D scaledCenter radiusNum 15 = jacobianValues 15 := by
  apply row_eq
  decide +kernel

private theorem jac16 :
    jacobianBox D scaledCenter radiusNum 16 = jacobianValues 16 := by
  apply row_eq
  decide +kernel

private theorem jac17 :
    jacobianBox D scaledCenter radiusNum 17 = jacobianValues 17 := by
  apply row_eq
  decide +kernel

private theorem jac18 :
    jacobianBox D scaledCenter radiusNum 18 = jacobianValues 18 := by
  apply row_eq
  decide +kernel

private theorem jac19 :
    jacobianBox D scaledCenter radiusNum 19 = jacobianValues 19 := by
  apply row_eq
  decide +kernel

private theorem jac20 :
    jacobianBox D scaledCenter radiusNum 20 = jacobianValues 20 := by
  apply row_eq
  decide +kernel

private theorem jac21 :
    jacobianBox D scaledCenter radiusNum 21 = jacobianValues 21 := by
  apply row_eq
  decide +kernel

private theorem jac22 :
    jacobianBox D scaledCenter radiusNum 22 = jacobianValues 22 := by
  apply row_eq
  decide +kernel

private theorem jac23 :
    jacobianBox D scaledCenter radiusNum 23 = jacobianValues 23 := by
  apply row_eq
  decide +kernel

private theorem jac24 :
    jacobianBox D scaledCenter radiusNum 24 = jacobianValues 24 := by
  apply row_eq
  decide +kernel

private theorem jac25 :
    jacobianBox D scaledCenter radiusNum 25 = jacobianValues 25 := by
  apply row_eq
  decide +kernel

private theorem jac26 :
    jacobianBox D scaledCenter radiusNum 26 = jacobianValues 26 := by
  apply row_eq
  decide +kernel

private theorem jac27 :
    jacobianBox D scaledCenter radiusNum 27 = jacobianValues 27 := by
  apply row_eq
  decide +kernel

private theorem jac28 :
    jacobianBox D scaledCenter radiusNum 28 = jacobianValues 28 := by
  apply row_eq
  decide +kernel

private theorem jac29 :
    jacobianBox D scaledCenter radiusNum 29 = jacobianValues 29 := by
  apply row_eq
  decide +kernel

private theorem jac30 :
    jacobianBox D scaledCenter radiusNum 30 = jacobianValues 30 := by
  apply row_eq
  decide +kernel

private theorem jac31 :
    jacobianBox D scaledCenter radiusNum 31 = jacobianValues 31 := by
  apply row_eq
  decide +kernel

private theorem jac32 :
    jacobianBox D scaledCenter radiusNum 32 = jacobianValues 32 := by
  apply row_eq
  decide +kernel

/-- The table agrees entrywise with the Jacobian on the entire cube. -/
theorem jacobianValues_eq : jacobianBox D scaledCenter radiusNum = jacobianValues := by
  funext i
  fin_cases i
  · exact jac00
  · exact jac01
  · exact jac02
  · exact jac03
  · exact jac04
  · exact jac05
  · exact jac06
  · exact jac07
  · exact jac08
  · exact jac09
  · exact jac10
  · exact jac11
  · exact jac12
  · exact jac13
  · exact jac14
  · exact jac15
  · exact jac16
  · exact jac17
  · exact jac18
  · exact jac19
  · exact jac20
  · exact jac21
  · exact jac22
  · exact jac23
  · exact jac24
  · exact jac25
  · exact jac26
  · exact jac27
  · exact jac28
  · exact jac29
  · exact jac30
  · exact jac31
  · exact jac32

private def contribution (i j : Fin 33) : ℤ :=
  magnitude (DyadicIV.sub (DyadicIV.fromInt (B * D) (if i = j then 1 else 0))
    (dot (inverseNum i) (fun k => jacobianValues k j)))

private theorem contribution_eq (i j : Fin 33) :
    contribution i j = magnitude
      (defectBox B D inverseNum (jacobianBox D scaledCenter radiusNum) i j) := by
  rw [contribution, dot_eq, defectBox, jacobianValues_eq]

/-- Add eleven entries to an already verified partial row sum. -/
private def addEleven (f : Fin 33 → ℤ) (s : ℤ) (n : ℕ) : ℤ :=
  s + f (Fin.ofNat 33 (n + 0)) +
    f (Fin.ofNat 33 (n + 1)) +
    f (Fin.ofNat 33 (n + 2)) +
    f (Fin.ofNat 33 (n + 3)) +
    f (Fin.ofNat 33 (n + 4)) +
    f (Fin.ofNat 33 (n + 5)) +
    f (Fin.ofNat 33 (n + 6)) +
    f (Fin.ofNat 33 (n + 7)) +
    f (Fin.ofNat 33 (n + 8)) +
    f (Fin.ofNat 33 (n + 9)) +
    f (Fin.ofNat 33 (n + 10))

private theorem split_sum (f : Fin 33 → ℤ) :
    sum33 f = addEleven f (addEleven f (addEleven f 0 0) 11) 22 := rfl

private theorem row_bound (i : Fin 33) (s t : ℤ)
    (h₁ : addEleven (contribution i) 0 0 = s) (h₂ : addEleven (contribution i) s 11 = t)
    (h₃ : addEleven (contribution i) t 22 ≤ qNum) : defectTest i := by
  have he : sum33 (contribution i) = ∑ j : Fin 33, magnitude
      (defectBox B D inverseNum (jacobianBox D scaledCenter radiusNum) i j) := by
    rw [sum33_eq]
    exact Finset.sum_congr rfl (fun j _ => contribution_eq i j)
  rw [defectTest, ← he, split_sum, h₁, h₂]
  exact h₃

private theorem defect00 : defectTest 0 := by
  apply row_bound 0
    12944826537530534102745536997396467486174888253000894108469295010044900937546839493438138515267
    705701894428201311304929408826137764160533790136667511663180276395908231126536886722407415516962
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect01 : defectTest 1 := by
  apply row_bound 1
    33386351537036151046242103050066824655281764141132630502015152308324509841973598548936421627003
    0xd85bdef866e4544c675641d5c6c7aab9975fa615fa64dd547134f946dbf9b2586dcc2b324edd3c85
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect02 : defectTest 2 := by
  apply row_bound 2
    55293699193965879471818929482636011420467776775311167546928674035065482370414901438187513784915
    0x16040f0e20154fbbf469f7840f6220784efba504841e2596f09e9299581f39944d26101ea88e7b903
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect03 : defectTest 3 := by
  apply row_bound 3
    78751759061674620150788501177725348368312345279282494488484089907441989892441346663631293630986
    0x1e7b431cbfd1371386c32920af618478bffd6e0706cc4ac3588638b74269f21426d5979130b7022df
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect04 : defectTest 4 := by
  apply row_bound 4
    104862574156989176322580458283754246496905387201451229144836063131028248407456630921768965789104
    0x26d897b0ac2a42dc02975e72ee2c6327b775ed38e322dcc963756cd42ea276fafc5052c994e928de2
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect05 : defectTest 5 := by
  apply row_bound 5
    136130820566599144908989551404399150889988107640316830910734704943994033724360094487909528679704
    0x2f1a02e099f30013b7c3f0382aebb8e1c7a2e9e42eae28e0ebf99d485a00787b95d08a15785a41fa7
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect06 : defectTest 6 := by
  apply row_bound 6
    178525134530226526880201508696994297881356370078248012730273351538098809938433993798080652067166
    0x37506a1b8149e6bacab72a44361bd722b8a84e685ca777345e7eaf6fd0669751b4832df4b63b547ac
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect07 : defectTest 7 := by
  apply row_bound 7
    246335261931587072976782314323776229196644016106006813771005928362510047784413657834978408398698
    0x3fb0fbb67599ffce63cef85f244aa7dca58689f1facba3ab4b036c1a556113cc33306aae95699541b
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect08 : defectTest 8 := by
  apply row_bound 8
    367626319896912062836599474228787550707342891258276935214478182171290231658553885648716971616076
    0x48b742c62711f28cbdd0e6afc0017709abbb8eef46264543a8d50c7643840912a5dc71866c37171e8
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect09 : defectTest 9 := by
  apply row_bound 9
    555917086119086302766126900296204367400795607064216620003754756097813451303240677836035670789272
    0x533c7a88a5d72a8ca1b90141d7f410d7ca6ff0c9655a64c78208b404254d03a530484fda089bcbbe4
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect10 : defectTest 10 := by
  apply row_bound 10
    534132008070234066379152738075475734828791260300137048548156778230062778489197947873393451225842
    0x6000e083c1b56ac5f4ffb9be1fdb86124f958a6b3f64eb93edf98f61fd702019e7ec5dfc4a9221cf1
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect11 : defectTest 11 := by
  apply row_bound 11
    297160887441873667764421916668060735651408717913055950364763376388804912071092265733691428335396
    0x6deb69f2e3435864927857ab3b79e348cd2dd47c741b3e053737098f5b1919da5e1c4c61af7001c9d
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect12 : defectTest 12 := by
  apply row_bound 12
    113708875664864302030957669908020365434098002422551122836968174286136759693182524551168600184318
    0x7719e690bd8f081dad78fd895d1d63ecbae6aec3c7f4486e419fd16d844a1df67b8fbf2ec06d27282
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect13 : defectTest 13 := by
  apply row_bound 13
    49861742857983036851740649165506993638912572073391919049638809947924788286813535484046716304306
    0x7021d427dc48eb6d66a50bc15ab7dbfe41d30656032015d5cbb44dd0d4efedc5d9c73bd7dc89fb3a9
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect14 : defectTest 14 := by
  apply row_bound 14
    19313092255548911306621454837871103409855804728060871842869648662201434732941108050632812038547
    0x4efd88278ed5305f363af34136897086d998e5ce0c8d124d33016d6a00e2fcb31034d628c7e5c0ed1
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect15 : defectTest 15 := by
  apply row_bound 15
    4495642837137929353993409414651227451503039967030184116276608213683216153024341978575028959461
    0x17c8c9ccaced7b20c3b23efdb442dd3aca3f5975df0c23065a61b61817114a6d6dbd83404817a6691
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect16 : defectTest 16 := by
  apply row_bound 16
    0x1ef694242d1878faaa1b243ed8615d84cd78b2b61566fccadc794d8de3c3f5b07ddbd90edc32dd882
    0xaeeabd5c633bbd8e7549f486691c73c0675030dc6a5145c29f6a9cc641d8f9e6b3496543e7010f6eee
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect17 : defectTest 17 := by
  apply row_bound 17
    0x84dc944d9f40963543779f3a7eace3f11799bbb5010571094fbb8c36c934818d4934fa1bc901be3e
    0x8e745ebf8dc7a0b64929b3041405db6854ab94beb983c3ac486fa75e06e52b6c308060051c43527f92
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect18 : defectTest 18 := by
  apply row_bound 18
    0x23bf817ae1f80511a6483798f99647264ebfed925c38aabf7410a2770a37d9a15097baa021a532090
    0x6f5c8d5b2788849da47d76aeb2ad7aca36bac46946753af6132b66c3187326d718cadd3233a6fb5beb
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect19 : defectTest 19 := by
  apply row_bound 19
    0x1433b8b92923b3c51d5919cfc4409303f2c25de4de8a9e8aa146c03209aae5360d67c9269cb0dfd4e
    0x669abc1de4c1ce0ad84cdacf7f6481c74a7ec88c83032d2849db149fddedd3ff54aa348797d6cbe667
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect20 : defectTest 20 := by
  apply row_bound 20
    0x1413b1cf92e5b617a6a94e11cedadbf8f979cd44f63aa5d0d19152b384fd93596b9ee7a4aa45a91c4
    0x62f02b20e1a47e0f890f76e76d8fc071aafbfce529b047695fe394fca4bcc1b1b1c2eb45ea4d65039b
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect21 : defectTest 21 := by
  apply row_bound 21
    0x212252d984a962adc79eedc54457ba0379844ffee2516b3aebbc7e885a539e0922b42061b6c4a7295
    0x6a0975c3d8868af33b618e0ed32934571b0f5f2048a262af3ef052d7f5296a23d9fe591766b659a0a6
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect22 : defectTest 22 := by
  apply row_bound 22
    0x12a9194e6612825f03c1cbb10f9f18ee62437dd7230b9543d45f3d000065f97b3a5875781febac34b
    0x65a79c54e93ed9f6ff971b9a6e903fe7542c302716abe6fe0968142b311f1d8873561737a3d2b09f55
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect23 : defectTest 23 := by
  apply row_bound 23
    0x19885e3b4259dc31c87ee4e66e931ae58f6e7ea33e42698fec0e1d7c7f250f0f0025e1f415daea3e6
    0x5b9938f7444e37f49262ad2b65057322c46b8d8f829cfb07942300b63bd3629a8ffa4f6eed2571d244
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect24 : defectTest 24 := by
  apply row_bound 24
    0x1f31dce2dfa906de17d7585cc17bf72bbd245a8c2e022c1bfc450b3ec468506f9fd6ccd5e4d73e9a1
    0x4dde9248b8dd2423a1dbbf52c708b604b8751bcdddcc733977714c87bd97ea6903f889ab60a261ae19
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect25 : defectTest 25 := by
  apply row_bound 25
    0xc59754e0b4dc54dc3c2f25227e6a1cf93ce3a66db97b786be9b12b7f04af004f0353025b402cc5f8
    0x62cfe086f259654837fb4b3d3e889371cde81a57980db96a8e6def3264f40eb35e27e064546b6a3463
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect26 : defectTest 26 := by
  apply row_bound 26
    0x1a8169b65f0955f6aa5b5a9cf5173c65a6fc08a2e76ed8fd304a7f1361eafb2bcfd8a815a2ea75e15
    0x6705223d4dfcc4f4692cc657a61c192d51e92daa237efdf7e6206b3e7a7b26128a33af4bdea0d53980
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect27 : defectTest 27 := by
  apply row_bound 27
    0x1f648852c1324c053a864172985d433e832f6f365173ad77ffa44ab27c1262e835d30b45da7c330fe
    0x671ef715250432a2891f31b9a3f5c491df521e3f08f36e4964b8f11388824da3cdc6ae0780da5cb2f1
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect28 : defectTest 28 := by
  apply row_bound 28
    0x9cc220b56e867c50454ecb4be7df087102ffabf140139b9da2aebc31eea261d36f0f07454f179c98
    0x5f083132476d887dc6ed3c93d9795a53e93a88ddc6b7833eafefe3edb0bd47b6170fa19c3f260ff95f
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect29 : defectTest 29 := by
  apply row_bound 29
    0x202d221987c743ac0b8c77a37c26a9386fb21b7f8bf0df2a968c602abc69106f14232007b01a37ff9
    0x6900b18fbb0d9c448703f26a5ef9ba3cfa469b8b807482c48ea199d2830c12625d052e1d9bde7904ab
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect30 : defectTest 30 := by
  apply row_bound 30
    0x1b4a2e92777895b6de62f16aab8a73fa4883c85a7473744ea5466534ad280f9f148e36236af4b0e7f
    0x7ae93b8981529f21d7671bec9ee677069538f7956188eedb38dde5f2c30647e82d3adc483100475df0
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect31 : defectTest 31 := by
  apply row_bound 31
    0xd2211e15ad0e00b8b735572c34a008c2af2504e5dcb37a2b363631f5c59289414435949515471321
    0xa15281ec271fd86c2acc542692b90ce567131216caf6b2f416b0f9cfb57495c2100262eaa92819c54b
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem defect32 : defectTest 32 := by
  apply row_bound 32
    0x13397608b3c799df4da29709970c1e322a572b76e7a59038563f84ce55aaf2659adefd0cc309a99ac
    0x5be832839d0b2a6ff843980fd542dd7641ed5a7b193d804bbd4f155144d5a56d49b192156115957bcf
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The 33 absolute row sums of the interval defect all meet the bound. -/
theorem defect_tests (i : Fin 33) : defectTest i := by
  fin_cases i
  · exact defect00
  · exact defect01
  · exact defect02
  · exact defect03
  · exact defect04
  · exact defect05
  · exact defect06
  · exact defect07
  · exact defect08
  · exact defect09
  · exact defect10
  · exact defect11
  · exact defect12
  · exact defect13
  · exact defect14
  · exact defect15
  · exact defect16
  · exact defect17
  · exact defect18
  · exact defect19
  · exact defect20
  · exact defect21
  · exact defect22
  · exact defect23
  · exact defect24
  · exact defect25
  · exact defect26
  · exact defect27
  · exact defect28
  · exact defect29
  · exact defect30
  · exact defect31
  · exact defect32

/-- Both tests for each of the eleven triples used by the optimality argument. -/
theorem blocks (i : Fin 11) : Paper46Scalar.block i :=
  ⟨⟨Paper46Arithmetic.residual_tests _, defect_tests _⟩,
    ⟨Paper46Arithmetic.residual_tests _, defect_tests _⟩,
    ⟨Paper46Arithmetic.residual_tests _, defect_tests _⟩⟩

open Polynomial Paper46Rows Paper46System

/-- The witness cube contains exactly one zero of the full 33-equation system. -/
theorem existsUnique_zero :
    ∃! z : Fin 33 → ℝ,
      z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100) ∧
        ∀ r : RowIdx, evalFReal (unpack z) r = 0 :=
  existsUnique_zero_of_blocks blocks

/-- The degree-33 contact polynomial is admissible and uniquely maximizes
the derivative at zero in the specified odd polynomial family. -/
theorem optimality :
    ∃ (z : Fin 33 → ℝ) (h : ℝ[X]),
      z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100) ∧
      (∀ r : RowIdx, evalFReal (unpack z) r = 0) ∧
      (∀ x, (oddPoly h).eval x = Paper46Rows.value z x) ∧ admissible h ∧
      ∀ g : ℝ[X], admissible g →
        (derivative (oddPoly g)).eval 0 ≤ (derivative (oddPoly h)).eval 0 ∧
        ((derivative (oddPoly g)).eval 0 = (derivative (oddPoly h)).eval 0 → g = h) :=
  optimality_of_rows blocks

end Paper46Defect

end

end Papers.other_five_squarings
