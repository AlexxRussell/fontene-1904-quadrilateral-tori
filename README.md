# Legendre Independence for Quadrilateral Tori and Higher-Genus Polyhedral Maps

**Alexander J. D. Russell** · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · Version 1.0.0 · Zenodo DOI: [10.5281/zenodo.25678334](https://doi.org/10.5281/zenodo.25678334)

[Read the paper (PDF)](paper/fontene.pdf) · [LaTeX source](paper/fontene.tex) · [Lean 4.33.1 formalization](lean/) · [Citation metadata](ZENODO_METADATA.json)

## Main Theorem

In 1904 Georges Fontene discovered a projective closure relation forcing Jacobian dependence among the nine face-coplanarity equations of a $3 \times 3$ quadrilateral torus, highlighted by Ernst Steinitz (1922) as the fundamental genus-one failure of Legendre's condition. Answering both parts of Question 19 of *Forgotten Open Questions II*:

1. **Uniqueness of $(3, 3)$:** Among all $p \times q$ quadrilateral tori with $p, q \ge 3$, $T_{3,3}$ is the **unique** pair whose $pq$ planarity equations are generically dependent. Every $(p, q) \ne (3, 3)$ admits explicit full-rank real rational and geometrically embedded realizations, and over $\mathbb{C}$ has generic full Jacobian rank $pq$ on every irreducible algebraic component of its realization locus.
2. **Genus-one and higher-genus classification:** Iterative node deletion reduces any universally dependent polyhedral map of genus $g \ge 1$ to a core satisfying $A + J/2 \le 8h - 8$. In genus $1$, every candidate is a $4$-valent torus quadrangulation $\mathbb{Z}^2/\Lambda$ avoiding $[-2, 2]^2$, and $T_{3,3}$ is the unique dependent torus with a period of length $3$. In genus $g \ge 2$, the stress-transport matrix has width at most $72(g - 1)$, an exact integer Hermite-trace procedure decides the full defect spectrum (both non-degenerate and embedded), and connected sums of $g$ copies of $T_{3,3}$ provide universally dependent realizable maps in every genus $g \ge 1$.

## Formal Verification (Stock Lean 4.33.1)

The principal classification theorem `LegendreMap.principal` is formally verified in unmodified stock Lean `4.33.1` (`lean/Joint.lean` and `lean/RefereeIndependentCheck.lean`), passing clean-room `leanchecker --fresh` replay using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Acknowledgements and Use of Automated Tools

The author directed the investigation, formalization, and verification and takes full responsibility for the mathematical content. Large language models and automated reasoning tools were used to assist with proof search, literature checks, drafting, and Lean 4 formalization. The unmodified Lean 4.33.1 kernel independently checked `LegendreMap.principal` using only `propext`, `Classical.choice`, and `Quot.sound`.

## License

Dual license: CC-BY-4.0 for the manuscript and explanatory prose; MIT (see [LICENSE-CODE.txt](LICENSE-CODE.txt)) for the Lean formalization.
