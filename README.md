# Sharp Quadratic Integral List-Coloring and χ(G) ≤ ω(G)² for All Finite P₅-Free Graphs

Qian Peng and Peiwei Wu · December 28, 2026  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Verification program](verify.py) · [Repository](https://github.com/zxcipo753/quadratic-chi-boundedness-p5-free-graphs)

## The result

Choose any maximum-weight clique in a finite graph with no induced five-vertex path. Give its vertices disjoint sets of labels, one label per unit of nonnegative integer weight. At each vertex $v$, let $S_v$ collect the labels of clique vertices nonadjacent to $v$, counting a clique vertex as nonadjacent to itself.

Theorem 1.1 assigns $b_v^2$ distinct ordered pairs from $S_v \times S_v$ to each vertex of weight $b_v$. Adjacent vertices receive disjoint sets. The palette has size at most $\omega_b(G)^2$, where $\omega_b(G)$ is the maximum clique weight. The list guarantee is specific to these clique-derived lists.

Corollary 1.2 gives $\chi(G) \leq \omega(G)^2$ for unit weights. Section 6 illustrates the construction on eleven vertices. Appendix A proves that every exponent below two fails even with an arbitrary multiplicative constant. The example leaves open possible logarithmic improvements to the upper bound.

The earlier [fractional coloring result of Wu and Peng](https://doi.org/10.5281/zenodo.25693308) supplies the motivation for the row property. All proofs needed here are included in the manuscript.

## Reproduction

Run from the package directory. Check the distributed files before rebuilding, since PDF metadata can vary between builds.

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 verify.py
tectonic main.tex
```

The verifier uses Python 3.8 or later and its standard library. Assertions must be enabled. A successful run prints `PASS`. The TeX source contains its bibliography and diagram. Tectonic may need to retrieve standard packages on its first run.

## What the verifier checks

- It generates the $P_5$-free graphs by extending each smaller representative by one vertex and removing isomorphic copies. With unit weights it tests every choice of maximum clique on each representative through order eight, including 17,221 nonempty graph-clique pairs and a separate empty case.
- For positive orders through five it also checks all weight vectors in $\{1,2\}^n$ and all corresponding maximum cliques. At orders six and seven it tests two additional weight vectors per representative. Further cases exercise zero weights, nested quotient calls, joins and disjoint unions.
- The construction checks the row modules, predecessor groups, matching constraints, child palettes and incoming counts. A separate final check reads the returned pairs against the input graph and label owners, testing list membership, exact demands, disjointness on edges and the total palette bound.
- Two three-child joins test a shared label that covers only the two children it meets. The eleven-vertex test inspects both ten-color deliveries and the sixteen retained colors.
- The program checks the budget identity on all 812,240 admissible tuples with $1 \le s \le 64$. It checks the rational constants of Appendix A and selected parameter values at $k=12,13,24,100,1000$.

These finite checks illustrate the construction and test its implementation. The general induction and the probabilistic existence argument are proved in the paper.

## Lean 4 formalization

The archive `PFive-Lean4-verified.tar.gz` provides an end-to-end Lean 4 formalization of all eleven numbered statements in the paper (Theorem 1.1, Corollary 1.2, Lemmas 2.1–5.1, Proposition A.1, and Lemmas A.2–A.3) with zero custom axioms. Extract the archive and consult `LEAN_BUNDLE/README.md` and `LEAN_BUNDLE/SCOPE.md` for exact statement mappings and replay instructions.
