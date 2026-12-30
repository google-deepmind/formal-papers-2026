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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionCutoffVerify

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform error needed to absorb the signal in the combined model
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift.Cutoff

open Set Filter Topology
open scoped RealInnerProductSpace Real


/-- `fitCombined` has type `FitData` in uniform error needed to absorb the signal in the combined
model. -/
def fitCombined : FitData := ⟨combined,
    ⟨⟨-(0x10f336bedfdf161fb77715fd8675df1c78339e5c07aa2
    * 2 ^ 288 + 0x6aafe9bd10cc0cf593b745763802b3884d7c31f225dfe5c9b87a113c40f245fef3b2000),
    (0x29b45531028e0dffe9e2d52821d2bc09bae8b63debfa
    * 2 ^ 288 + 0x672000c63fed772829ff754f741ee78a76e3100b4f13303d23308a8c49e0ddc16ee7e000)⟩,
    ⟨(0x3c9e1454f3490566190d7609c9dea49b7e1f66729
    * 2 ^ 288 + 0xa0933971021fee0b13b6455e63fb6b92df1872046619f44ba4dd441c7ae2c0a983404000),
    (0x144f8eff6f8ee972e6127a596d5ed795ebb501564
    * 2 ^ 288 + 0x9410f5cdeecdb1b7e6ec0a1a1e3b76a235243238ec6b7f63623976ac95d2c260d831dc00)⟩,
    ⟨0,
    0⟩,
    ⟨(0x83d178758dc7b655
    * 2 ^ 288 + 0xdde5973207d03cd624fd9357cf5fe61c2cae0337ea3a5180115f9831b292537f3be7ca01),
    (0x4744939ed2dfd77c3
    * 2 ^ 288 + 0x58474a7100b220ac0d33b6a3997a4b9af2dc6b7b82cd2fa2c160e78c64dd1fe01d0efed8)⟩⟩,
    (0x13a140c09c5329cf9cbd6bb
    * 2 ^ 288 + 0x465ae48fa967990aafdf9541f8364efce66aad8b456b8e62180416b0febc0a5a1b8b9107),
    (0x83b968d38ef565799f22df9b382ccd5ca5cd116e6
    * 2 ^ 288 + 0x1cafece8c606a8853fca92f86ea153b42863b97a4c42e7565b16ddbe88eeef1e888d8a25)⟩

/-- `idsCombined` is given by
`[(0,2396836989499889680384),(169,1881010257447994478423),(225,2227815757884671479271),(226,
    975013785315713634759),(400,2519323209783554985765)]`.
-/
def idsCombined : List (ℕ × ℕ) := [(0,2396836989499889680384),(169,1881010257447994478423),(225,
    2227815757884671479271),(226,975013785315713634759),(400,2519323209783554985765)]

theorem boundCombined : Thresholds combined 11719782899896141 11719782899896142 := by
  exact verified fitCombined idsCombined (by decide +kernel)

end QuantumLearning.Receiver.Decision.Drift.Cutoff


end

end Papers.quantum_learning_and_measurement
