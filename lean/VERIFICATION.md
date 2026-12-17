# Verification on 17 December 2026

Lean 4.31.0 elaborated the 9 proof modules in `RareSwitchingTracking/`. Each compiled module passed a separate `leanchecker --verbose` replay. The import file [`RareSwitchingTracking.lean`](RareSwitchingTracking.lean) was then compiled against those same modules and passed its own replay. The check used prebuilt dependencies with Mathlib at `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`.

[`CheckAxioms.lean`](CheckAxioms.lean) printed the dependencies of 66 selected declarations. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`.

See the [statement guide](SCOPE.md) for the hypotheses and the arguments that remain outside Lean. The [replay instructions](REPLAY.md) give the Lake commands for a fresh checkout.

## SHA-256 of the release inputs

```text
7ec4600fe4bfa1a09729211e4f86229c60c6454050fadce798cf4fa92eebda77  CheckAxioms.lean
e6bb0cc4b202020d9032ddb8053da1c4cd2333dec58ba88c3779c1abda2bcc74  RareSwitchingTracking.lean
e4e863f834ec7c66a1fff42e5623e961055989b01d0fa4278b46ba5981c9a269  RareSwitchingTracking/ArmPassage.lean
34ad682225b00eb054d9929948bf24e79c990e529d726d9c8e8accf32d85551e  RareSwitchingTracking/CounterWitness.lean
bf3ccd75e0fa46f75a904b180905219bc83087b04b8e1149ec1f14e7da5dedda  RareSwitchingTracking/DiscountOccupation.lean
6352087d928db98ddad701d179bd2435fd24784ed5bfcbfc4d4d80ee11f5e2cf  RareSwitchingTracking/FiniteExamples.lean
3b2178cbaa6cd1ee594a342bc39d8577c971b803e50ffd5d5faa11db1fd7b88a  RareSwitchingTracking/FrontierCurves.lean
cd05ec2998057b7af611cd914281cc67c67d16e3b4be583d3fe73af7a87dbfec  RareSwitchingTracking/MainTheorems.lean
e2ddc13c0170a737d5cf0f2778e7ccc749f0f57e5ee52d9389de5284230f2710  RareSwitchingTracking/Parameters.lean
2f5612379e7e3e3ec21f202b5c0a8a284f8f51739efef4624a7661c8aa2a2e63  RareSwitchingTracking/PosteriorCover.lean
9ac185da3f1f657c1cd111310f02e84e1f6617c3bf07616330c95256d1449e6b  RareSwitchingTracking/SignCounters.lean
74a4ec86bc3e59fa674367e2e986546aeaabc400260782e046ac79fc190ecb07  lakefile.toml
efac0b94923b2d8b6840cd35be9177ad0fc5ab2332f4f4311c98712cee92fdee  lean-toolchain
```
