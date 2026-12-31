# Explicit hypotheses and scope

Arkolakis, C., Costinot, A., & Rodríguez-Clare, A. (2012), “New Trade Models,
Same Old Gains?”, *American Economic Review* 102(1): 94–130,
[DOI 10.1257/aer.102.1.94](https://doi.org/10.1257/aer.102.1.94).

**Numbering.** All internal equation, appendix and page references, including
(9)–(12), (A10), (A13)–(A14) and Appendix A1, follow the
[MIT DSpace post-peer-review manuscript](http://hdl.handle.net/1721.1/61737)
dated 29 Dec 2010. This numbering **has not been verified** against the
published AER print version (pp. 94–130).

The following qualifications describe the Lean statements. They do not
assert errors in the published article. The [source map](source-map.md)
identifies the declaration for each claim.

## Appendix A1 and Proposition 1

* **Countries and signs.** Exporter `i` and importer `j` belong to `Fin n`.
  Having an importer supplies a witness that the index set is nonempty.
  The common trade elasticity `ε` is strictly negative. Each delivered
  cost, expenditure share, price index and nominal income is positive on
  `[0, 1]`. These assumptions justify division, real powers and logarithms.
* **Differentiability.** `MacroPath` specifies `HasDerivWithinAt` witnesses
  for every cost and share and for the price index, with derivatives
  continuous on `Set.Icc (0 : ℝ) 1`. This gives C¹ regularity, including
  one-sided derivatives at the endpoints. Uniqueness on that interval
  justifies differentiating equalities known only along the path. The
  mean-value argument applies to the entire interval.
* **Normalisation.** At each date, shares sum to one. The domestic cost
  and nominal income equal their initial values. The resulting zero
  derivatives are proved. Fixing income is what gives the minus sign
  between changes in log real income and log prices.
* **Partial — Lemmas 1–2 and the macro route to (9)–(10).** The two inputs are
  the price envelope (A10) and the R3 simplification of the relative log-share
  response (A13) (from which Lean derives the price response (A14) in
  `Proposition1.lean`). Lean proves the implications from these inputs. It does
  not derive Lemma 1 from the underlying Armington or Eaton–Kortum
  perfect-competition integrals, nor Lemma 2 from the Krugman or Melitz
  monopolistic-competition integrals.

## Autarky and comparative statics

* **Boundary of the positive-share model.** A unit home share and positive
  foreign expenditure cannot coexist. `MacroPath.domestic_lt_one` and
  `StructuralEconomy.domestic_lt_one` make this explicit. The endpoint
  corollaries assume a unit final share and so apply literally only in
  the single-country case under strict positivity.
* **Two interpretations of (10).** `MacroPath.tendsto_autarky` takes a
  sequence of admissible paths with common initial domestic share and
  elasticity, and assumes terminal domestic shares converge to one. It
  proves convergence of the welfare ratios. `StructuralEconomy.autarkyWelfare`
  instead evaluates the CES index with only the domestic term, holding
  nominal income and domestic supply conditions fixed. This yields the
  exact autarky comparison without requiring an infinite trade cost.
* **Domain of gains.** The strict bounds and the elasticity comparison
  require `0 < λ < 1`. The strict comparison across domestic shares allows
  the upper endpoint `λ = 1`, where the loss is zero. A larger signed
  elasticity on `(−∞, 0)` means a smaller absolute elasticity and a larger
  positive exponent `−1 / ε`.

## Structural gravity and Proposition 2

* **Complete — CES-Armington instance.** The bilateral weight `χᵢⱼ`, exporter
  mass `Nᵢ`, labour `Lⱼ`, wage `wᵢ` and trade cost `τᵢⱼ` are strictly positive.
  Fixed `ε, χ, N, L` and C¹ wage and trade-cost paths generate the two
  differential identities. The importer wage and its domestic trade cost
  stay fixed along this path. Thus delivered domestic cost and the domestic
  wage bill are constant. Projecting time onto `[0, 1]` in
  `StructuralPath.state` merely extends the endpoint states outside the
  interval.
* **Complete — direct comparisons.** Two economies share the country set
  and `ε, χ, N, L`. Finite-shock (9) requires unchanged `τⱼⱼ`, with no
  smooth path or wage normalisation. The factor `ŵⱼ` enters both domestic
  delivered cost and nominal income `Y′ⱼ = ŵⱼ Yⱼ`, so it cancels from (9).
  Real income is the wage bill divided by the price index. The real wage
  divides the wage alone by that index.
* **Complete — hat algebra for fixed exporter masses.** A hat denotes a
  counterfactual level divided by its positive baseline. The bilateral share
  equation (B3) (`lamHat_eq`) allows all wages and trade costs to change; its
  inverse-sum domestic specialisation with unit domestic hats is equation (11)
  (`domestic_lamHat_of_fixed`). Counterfactual trade balance for every exporter
  gives (B5) (`wage_eq_hats`), which is equivalent to equation (12) since
  `Yᵢ > 0`. The
  equations characterise the wage changes conditional on balance. Existence,
  uniqueness and a numerical solver for those changes are outside scope.
