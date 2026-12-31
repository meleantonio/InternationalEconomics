# New trade models, same old gains? A Lean formalisation

This is the standalone `ArkolakisCostinotRodriguezClare2012/` project in
[LeanEconomics/InternationalEconomics](https://github.com/LeanEconomics/InternationalEconomics).
[Return to the library index](../README.md).

Arkolakis, C., Costinot, A., & Rodríguez-Clare, A. (2012), “New Trade Models,
Same Old Gains?”, *American Economic Review* 102(1): 94–130,
[DOI 10.1257/aer.102.1.94](https://doi.org/10.1257/aer.102.1.94).

**Numbering.** All internal equation, appendix and page references, including
(9)–(12), (A10), (A13)–(A14) and Appendix A1, follow the
[MIT DSpace post-peer-review manuscript](http://hdl.handle.net/1721.1/61737)
dated 29 Dec 2010. This numbering **has not been verified** against the
published AER print version (pp. 94–130).

The library contains **59 theorems** and audits **155 declarations**,
including structure constructors and projections.

## What the proofs establish

For importer `j`, let `λⱼⱼ` be the share of spending on domestic goods, `ε < 0`
the trade elasticity and `W = Y / P` real income. Proposition 1 says that two
observations of the domestic share and the elasticity determine the welfare ratio

```text
W₁ / W₀ = (λⱼⱼ,₁ / λⱼⱼ,₀) ^ (1 / ε).
```

Since the exponent is negative, a fall in the domestic share raises real income.
The fraction of real income lost on moving to autarky is
`GFT(λ, ε) = 1 − λ ^ (−1 / ε)`. It falls strictly as the domestic share rises
and increases strictly with `1 / |ε|` for a fixed share between zero and one.

* **Partial — macro-differential Proposition 1 and Corollary 1.**
  `MacroPath.proposition1` and `MacroPath.corollary1` prove (9) and (10)
  from the price envelope (i) and relative import demand (ii). The proof
  establishes constancy of `log W − (1 / ε) log λⱼⱼ` on the closed interval.
  The general derivation of Lemma 1 (perfect competition: Armington or
  Eaton–Kortum) and Lemma 2 (monopolistic competition: Krugman or Melitz)
  from micro-level integrals remains outside this formalisation.
* **Complete — structural CES-Armington gravity.** In `StructuralGravity.lean`,
  `StructuralPath.toMacroPath` constructs an instance with no additional axioms
  from C¹ wage and trade-cost paths. It proves both (i) and (ii) by
  differentiating the CES price index and expenditure shares.
* **Complete — finite shocks and Proposition 2 for this structure.**
  `StructuralEconomy.SameFundamentals.proposition1` proves (9) directly
  between states with unchanged domestic trade cost, even if the domestic
  wage changes. The same namespace gives bilateral share response (B3) in
  `lamHat_eq`/`lam_eq`, domestic share response (11) in
  `domestic_lamHat_of_fixed`, and counterfactual wage balance (B5) (equivalent
  to (12) since `Yᵢ > 0`) in `wage_eq_hats`. The wage equation assumes
  counterfactual trade balance.
  Labour is fixed, so nominal income changes in proportion to the wage.

**Autarky.** Strictly positive shares rule out a unit domestic share when
there is another exporter. Alongside the conditional corollaries,
`MacroPath.tendsto_autarky` proves the limiting formula as the terminal share
tends to one. `StructuralEconomy.autarky_ratio` gives the exact comparison
with a domestic-only CES consumption set for any importer.

See the [source map](docs/source-map.md) for the equation-by-equation
correspondence and [corrections](docs/corrections.md) for the hypotheses
and limits of each result. All Lean names are relative to
`ArkolakisCostinotRodriguezClare2012`.

## Library map

| Module | Theorems | Audited declarations | Contents |
| --- | ---: | ---: | --- |
| [Model](ArkolakisCostinotRodriguezClare2012/Model.lean) | 5 | 55 | Paths, normalisation, share derivatives and structural primitives |
| [Proposition1](ArkolakisCostinotRodriguezClare2012/Proposition1.lean) | 15 | 16 | Log derivatives, (9)–(10), the autarky limit and comparative statics |
| [StructuralGravity](ArkolakisCostinotRodriguezClare2012/StructuralGravity.lean) | 39 | 84 | Positive CES shares, the structural path, domestic-only welfare, finite shocks and (11)–(12) |

## Build and verify

From the repository root, with elan and Python 3.12+ installed, run

```sh
cd ArkolakisCostinotRodriguezClare2012
lake exe cache get
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

Lean and Mathlib are pinned to `v4.34.0`. CI fetches the Mathlib imports
listed by the modules in [the manifest](proof-manifest.json) and their
dependencies. The verifier rebuilds, freshly elaborates the combined source
without importing compiled project modules, and audits each declaration.
Warnings fail verification. The only allowed axioms are `propext`,
`Classical.choice` and `Quot.sound`. The [audit record](verification/verification.json)
contains the source hashes and the dependencies of each declaration.
