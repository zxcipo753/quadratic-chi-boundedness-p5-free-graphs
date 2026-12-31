# Coloring P₅-free graphs with at most ω(ω+1)/2 colors

Qian Peng and Peiwei Wu · December 28, 2026  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript](main.pdf) · [Manuscript source](main.tex) · [Verification program](verify.py) · [Repository](https://github.com/zxcipo753/quadratic-chi-boundedness-p5-free-graphs)

The first release on December 28, 2026 ([archived at Zenodo](https://doi.org/10.5281/zenodo.25704293), under [concept DOI](https://doi.org/10.5281/zenodo.25694270)) established the square bound *Coloring P₅-free graphs with at most ω² colors*. The ordered refinement added on December 30, 2026 gives the triangular bound, a sharp example for its prescribed lists, and a stronger bound for arbitrary integer demands.

## The result

Every graph with no induced five-vertex path has $\chi(G)\le T(\omega(G))$, where $T(k)=k(k+1)/2$. Appendix A shows that no smaller exponent than two suffices. The order of growth of the largest possible chromatic number is still undetermined by a logarithmic factor.

Give the vertices nonnegative integer weights $b_v$. Choose any clique of maximum weight $\omega_b(G)$ and give its vertices disjoint sets of labels, one label per unit of weight. Let $S_v$ collect the labels of clique vertices nonadjacent to $v$, including $v$ itself if it belongs to the clique.

- Theorem 1.1 assigns $b_v^2$ pairs from $S_v^2$ at every vertex, with disjoint sets on adjacent vertices. Corollary 1.2 gives the square bound for ordinary coloring.
- Theorem 1.3 allows any order on the labels. Each vertex can receive exactly $T(b_v)$ pairs with $i\le j$ and $b_v(b_v-1)/2$ pairs with $i>j$. Keeping the first set gives $\chi_{T(b)}(G)\le T(\omega_b(G))$. The proof compares the incoming rows with an initial segment. Section 6 illustrates how two predecessors may contribute very different numbers of colors.
- Section 7 constructs graphs on which the specified maximum clique forces $T(k)$ distinct pairs at unit weights, although the ordinary chromatic number is $k+1$ for $k\ge2$. It also gives sufficient conditions on other label sets. The number of available labels then depends on their union. Arbitrary color lists need not work, as the example of $K_{35,35}$ in Section 1 shows.
- For nonnegative integer demands $d$, Section 7 gives $\chi_d(G)\le (57/50)W(d)^2$, where $W(d)$ is the maximum sum of $\sqrt{d_v}$ over a clique. The constant is exact for the minimum of the five displayed estimates. Even when the rule may depend on $W(d)$, the best asymptotic coefficient for the triangular rounding estimates is $29542/26565$. The corresponding optimum for the square rule is $40/21$. These limitations concern the estimates alone.

The [fractional coloring argument of Wu and Peng](https://doi.org/10.5281/zenodo.25694498) uses the same row property. All proofs needed here are included in the text.

## Reproduction

Run from the package directory. Check the distributed files before rebuilding. The PDF was compiled with Tectonic in deterministic mode using a populated package cache.

```sh
shasum -a 256 -c SHA256SUMS.txt
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -IB -W error verify.py
SOURCE_DATE_EPOCH=0 tectonic --only-cached -Z deterministic-mode main.tex
```

The verifier uses Python 3.8 or later and its standard library. Assertions must be enabled. A successful run prints `PASS`. The TeX source contains its bibliography and diagram. Tectonic may need to retrieve standard packages on its first run.

## What the verifier checks

- It generates the $P_5$-free graphs by extending each smaller representative by one vertex and removing isomorphic copies. With unit weights it tests every choice of maximum clique on each representative through order eight, including 17,221 nonempty graph-clique pairs and a separate empty case.
- For positive orders through five it also checks all weight vectors in $\{1,2\}^n$ and all corresponding maximum cliques. At orders six and seven it tests two additional weight vectors per representative. Further cases exercise zero weights, nested quotient calls, joins and disjoint unions.
- The construction checks the row modules, predecessor groups, matching constraints, child palettes and incoming counts. A separate final check reads the returned pairs against the input graph and label owners, testing list membership, exact demands, disjointness on edges and the total palette bound.
- Two three-child joins test a shared label that covers only the two children it meets. The eleven-vertex test checks deliveries of sizes $(10,10)$, $(10,1)$ and $(0,9)$ in the three regions and tests all interleavings of the label triples. The sharpness construction is tested at clique orders two through five.
- The program checks the budget identity on all 812,240 admissible tuples with $1 \le s \le 64$. It checks the rational constants of Appendix A and selected parameter values at $k=12,13,24,100,1000$.
- It checks 224,308 predecessor budgets for the two triangular regions with up to nine labels, and also checks initial rows. It tests the seven-color list obstruction and the minimum square charge on the five test demands.
- The five triangular rules are tested on demands from zero through 100,000. The verifier reproduces the 91 demand tests and 140 intervals of Section 7 with integer and rational arithmetic. A separate check evaluates the minimum at all 503 distinct left endpoints in $[4,2500)$, including the initial point. Two searches through 47 triangular and five square coefficient sequences certify the lower bounds for the limiting constants.

The graph tests are finite regression checks. The numbered results have mathematical proofs independent of the program. The uniform bound and the limiting constants for the rounding rules use the finite calculations in Section 7.

## Lean 4 formalization

The companion archive `PFive-lean4-v112.tar.gz` covers all twelve numbered results. In Theorem 1.3 both orientation counts hold for the same multicoloring, for any linear order. The proofs also give equality after Lemma 4.1, the two predecessor calculations in Section 6 and the mathematical deductions in Section 7. These include sharpness for the prescribed lists, the general list criterion, the $57/50$ bound and the limits $29542/26565$ and $40/21$ for the two rounding methods.

The 95 exported theorems use only propositional extensionality, classical choice and quotient soundness. Lean proves the required finite estimates and searches independently of `verify.py`. The historical results in the introduction provide context. Perfect divisibility for the whole class remains open.

Extract the archive next to this file. From the manuscript directory run the following checks with Python 3.9 or later.

```sh
tar -xzf PFive-lean4-v112.tar.gz
(cd PFive && shasum -a 256 -c SHA256SUMS)
python3 -IB -W error PFive/check_scope.py --source .
```

See `PFive/SCOPE.md` for the exact hypotheses and `PFive/README.md` for the distinction between the offline checks and proof replay.

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.
