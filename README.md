# Legendre independence for quadrilateral tori

Alexander J. D. Russell · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · [Paper](https://doi.org/10.5281/zenodo.25678334) · [Lean 4.33.1 release](https://github.com/AlexxRussell/fontene-1904-quadrilateral-tori/tree/v1.0.0)

Take a $p\times q$ grid of quadrilaterals wrapped around a torus, with $p,q\ge3$. A realization places its vertices in space so that the four vertices of each face lie in one plane and no other vertex lies in that plane. Legendre's condition asks that the $pq$ planarity equations have independent differentials. It can be met for every such torus except $3\times3$.

## Results

[Challenge.lean](Challenge.lean) contains six statements.

| Theorem | Content |
| --- | --- |
| `rank_classification` | Every torus has a realization, and one of full rank $pq$ exists exactly when $(p,q)\ne(3,3)$ |
| `three_by_three_rank` | Every realization of the $3\times3$ torus has rank 8 |
| `incidence_classification` | The same dichotomy for points and planes in homogeneous coordinates |
| `three_by_three_stress` | A stress on the $3\times3$ torus that vanishes at one incidence is zero |
| `component_rank` | For $(p,q)\ne(3,3)$ and any field, the rank is $pq$ at the generic point of each component whose generic point is a realization |
| `girth_stress_bound` | If all boundary walks have length at least $l\ge12$, the stress space has dimension at most $2l(g-1)/(l-2)$ |

A stress is a choice of weights on the incidences that balances at every vertex and every face. Its existence is the obstruction to independence.

## Scope

The targets are parts of the longer theorem `LegendreMap.principal` in [Joint.lean](TorusProofs/Joint.lean). That theorem also covers general face tables, transport of stresses, dimensions of components and connected sums. In `girth_stress_bound` the Euler relation and the walk lengths are hypotheses. The Lean statements do not claim that the realizations are embedded surfaces, and they do not classify quotient tori by period lattices. The paper treats both.

## Verification

[Challenge.lean](Challenge.lean) states the results independently of the [proof library](TorusProofs.lean). [Solution.lean](Solution.lean) supplies the proofs and prints their axiom dependencies. Only the Challenge contains placeholders. The [comparator configuration](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`.

With Elan, Git and bubblewrap on Linux, run the following commands at the repository root. The toolchain and manifest pin Lean and Mathlib to 4.37.1.

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

The [GitHub Actions workflow](.github/workflows/palomar.yml) runs Palomar's full mechanical preflight on pushes to `palomar`. [formalization.yaml](formalization.yaml) records provenance, scope, automated assistance and review. The [MIT licence](LICENSE) applies to my Lean code. The original paper retains its own licence.
