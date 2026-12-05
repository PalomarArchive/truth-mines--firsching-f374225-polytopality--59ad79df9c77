# Polytopality of Firsching's Neighborly 3-Sphere `F374225` (Lean 4)

This repository contains a standalone Lean 4.35.0 formalization proving unconditionally that **Firsching's 12-vertex 2-neighborly simplicial 3-sphere `F374225`** (M. Firsching, [*Math. Program.* 166 (2017), Theorem 21(iv) and Question 4](https://doi.org/10.1007/s10107-017-1120-0); [`arXiv:1508.02531`](https://arxiv.org/abs/1508.02531)) is **polytopal**: it is realized as the exact boundary complex of a full-dimensional simplicial convex 4-polytope in $\mathbb{R}^4$ with 12 explicit integer vertices in $[-70794, 70794]^4$ in strict general position.

Directly over Mathlib's `convexHull ℝ`, `Set.extremePoints ℝ`, `AffineIndependent ℝ`, `affineSpan ℝ`, `Matrix.det`, and supporting hyperplanes, the two Palomar Comparator-checked headline theorems in [`Challenge.lean`](Challenge.lean) establish:

1. **Polytopality of `F374225` (`FirschingPolytopality.firsching_f374225_polytopal`):**
   There exist 12 integer points `pInt : Fin 12 → Fin 4 → ℤ` with $|p_{\mathrm{int}}(i, k)| \le 70794$ whose real embedding $p : \mathrm{Fin}\ 12 \to (\mathrm{Fin}\ 4 \to \mathbb{R})$ satisfies `IsSimplicial4PolytopeRealization f374225Facets p`:
   - **Strict general position and full 4-dimensionality:** $p$ is injective, all $\binom{12}{5} = 792$ five-element subsets and all $\binom{12}{4} = 495$ four-element subsets are affinely independent, every nontrivial hyperplane in $\mathbb{R}^4$ contains at most $4$ vertices, and $\operatorname{affineSpan}_{\mathbb{R}} P = \top$ for $P := \operatorname{convexHull}_{\mathbb{R}}(\operatorname{range} p)$.
   - **Exact vertices:** $\operatorname{extremePoints}_{\mathbb{R}}(P) = \operatorname{range}(p)$.
   - **Exact facet realization:** every $F \in \mathrm{f374225Facets}$ has cardinality $4$ and spans a strict supporting hyperplane $H_F = \{x \mid \varphi(x) = c\}$ of $P$ with $\varphi(p(u)) = c$ for $u \in F$, $\varphi(p(v)) < c$ for $v \notin F$, $P \cap H_F = \operatorname{convexHull}_{\mathbb{R}}(p(F))$, and affinely independent vertices $p(F)$.
   - **Complete facet classification (no spurious facets):** a 4-element subset $F \subseteq \mathrm{Fin}\ 12$ lies in $\mathrm{f374225Facets}$ if and only if some nontrivial hyperplane through $p(F)$ leaves all $8$ remaining vertices strictly on one side; every nontrivial supporting hyperplane $H$ of $P$ cuts out $\operatorname{convexHull}_{\mathbb{R}}(p(S))$ for its on-hyperplane vertex set $S$ with $|S| \le 4$; and whenever $4 \le |S|$ (the 3-dimensional exposed faces / facets of $P$), there is a unique $F \in \mathrm{f374225Facets}$ with $H \cap \operatorname{range}(p) = p(F)$ and $P \cap H = \operatorname{convexHull}_{\mathbb{R}}(p(F))$.

2. **Combinatorial Structure (`FirschingPolytopality.f374225_combinatorial_pseudomanifold`):**
   The transcribed facet list `f374225Facets` is a 2-neighborly closed 3-pseudomanifold on 12 vertices with $f$-vector $(12, 66, 108, 54)$: $54$ four-element facets, all $\binom{12}{2} = 66$ edges, $108$ three-element ridges each contained in **exactly two** facets, and a connected dual facet-ridge graph.

Lean 4.35.0 verifies every proof with zero `sorry` outside [`Challenge.lean`](Challenge.lean), zero `native_decide`, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical context and exact scope boundary

- **Background (Miyata–Padrol 2015, Firsching 2017, Gouveia–Macchia–Wiebe 2023):**
  Miyata and Padrol ([*Exp. Math.* 24(4), 2015](https://doi.org/10.1080/10586458.2015.1015084)) enumerated all $556{,}144$ neighborly oriented matroids of rank $5$ on $12$ elements. Firsching ([*Math. Program.* 166, 2017](https://doi.org/10.1007/s10107-017-1120-0); [`arXiv:1508.02531`](https://arxiv.org/abs/1508.02531), Theorem 21(iv) and Question 4) realized $556{,}061$ of them (published in [`mo271/polytope-data`](https://github.com/mo271/polytope-data/tree/5ac1c22a04318eb9a944c06b79171c40c5d0eb58)), proved $82$ non-realizable via biquadratic final polynomials, and left `F374225` as the single undecided case (leaving the count of combinatorial types as "556 061 or 556 062" and asking in Question 4: *"Is there a 4-dimensional polytope on 12 vertices with facet list `F 374225`? Is it inscribable?"*, remarking that a negative answer was expected). Gouveia, Macchia, and Wiebe ([*J. Symbolic Comput.* 114, 2023](https://doi.org/10.1016/j.jsc.2022.04.013); [`arXiv:2109.15247`](https://arxiv.org/abs/2109.15247), Table 1 and Remark 18) also searched for linear-programming non-realizability certificates for `F374225` and left its realizability open.
- **What is proved unconditionally in Lean:**
  This repository proves that `F374225` **is polytopal**, settling the first half of Firsching (2017, Question 4) in the affirmative and deciding the sole remaining case of Theorem 21(iv). In particular, `F374225` has no final polynomial.
- **External census corollary (not formalized here):**
  Combining this theorem with the published Miyata–Padrol (2015) enumeration and Firsching's (2017) classification of the remaining $556{,}143$ cases settles the exact number of combinatorial types of neighborly 4-polytopes with 12 vertices as **$556{,}062$**. Neither the Miyata–Padrol enumeration nor Firsching's classification of the other $556{,}143$ cases is formalized in this repository.
- **What remains open:**
  Inscribability of `F374225` on $S^3$ (the second half of Firsching Question 4), realizability and inscribability of the 14-vertex sphere `T2775` (Question 5), and inscribability of the thirteen 10-vertex simplicial 4-polytopes (Question 2) remain open and are not addressed here.

## Explicit 12-vertex integer witness (`f374225IntPoint`)

The witness exported in [`FirschingPolytopality/Data.lean`](FirschingPolytopality/Data.lean) (all coordinates in $[-70794, 70794]$) is:

| Vertex | Coordinates in $\mathbb{Z}^4$ |
|---:|---|
| 0 | `(3096, 29190, -4945, -13571)` |
| 1 | `(12253, 16601, -4991, -4482)` |
| 2 | `(3065, 29705, -4037, -2690)` |
| 3 | `(3306, 23521, -5137, 1094)` |
| 4 | `(4141, 43275, -3553, -12014)` |
| 5 | `(-247, 34255, 5084, -10925)` |
| 6 | `(-14355, -70794, 13822, 28190)` |
| 7 | `(-12300, -60082, 10178, 5346)` |
| 8 | `(221, 24251, 10240, -11086)` |
| 9 | `(-10190, -49079, 6451, -18030)` |
| 10 | `(4278, -70729, -13539, 52994)` |
| 11 | `(3406, 21110, -5574, 2564)` |

## Proof architecture

Instead of appealing to Balinski's theorem on the polar polytope, the Lean development proves complete boundary coincidence directly:

1. **Algebraic bridge and general 4D convex geometry (`ConvexGeometry.lean`):** proves `det_matrix4_eq_det4` (bridging the explicit Laplace expansion `det4` to Mathlib's `Matrix.det`), Cramer non-singularity via `Matrix.adjugate_mul`, 5-point affine independence and full 4-dimensionality (`affineSpan = ⊤`), hyperplane capacity $\le 4$ under strict general position, unique normal scaling (`linearMap_eq_scale_cross4`), exact facet intersection `convexHull ℝ (Set.range p) ∩ hyperplane φ c = convexHull ℝ (p '' F)`, and extreme-point membership (`mem_extremePoints_of_supported_simplex`).
2. **Single-pass kernel verification (`Realization.lean`):** evaluates `checkQuadKernel` via `decide` (zero `native_decide`) across all $\binom{12}{4} = 495$ strictly sorted 4-tuples, certifying in one pass that all $\binom{12}{5} = 792$ five-point orientation determinants are nonzero (strict general position) and that all 8 off-hyperplane vertices lie strictly on one side of the hyperplane through a 4-tuple if and only if that 4-tuple belongs to `f374225FacetTuples`. Combining this with `linearMap_eq_scale_cross4` and the general convex-geometry lemmas establishes `f374225Point_realizes_f374225` and `firsching_f374225_polytopal`.
3. **Combinatorial invariants (`Combinatorics.lean`):** verifies in the Lean kernel (`decide`, double counting $2 \cdot |\text{ridges}| = 4 \cdot |\text{facets}|$, and an explicit BFS spanning tree rooted at facet `0`) that `f374225Facets` has $54$ four-element facets, all $66$ edges, $108$ ridges each contained in exactly two facets, and a connected dual facet-ridge graph.

## Repository layout

| File | Role |
|---|---|
| [`Challenge.lean`](Challenge.lean) | Minimal Mathlib-only definitions (`f374225FacetTuples`, `f374225Facets`, `f374225Edges`, `f374225Ridges`, `RidgeAdjacent`, `hyperplane`, `IsSupportingHyperplane`, `IsStrictSupportingHyperplane`, `IsSimplicial4PolytopeRealization`) and the two compared headline theorems |
| [`Solution.lean`](Solution.lean) | Solution root importing `FirschingPolytopality` for Palomar Comparator |
| [`FirschingPolytopality/ChallengeDefs.lean`](FirschingPolytopality/ChallengeDefs.lean) | Byte-identical header and shared core definitions mirroring `Challenge.lean` |
| [`FirschingPolytopality/Data.lean`](FirschingPolytopality/Data.lean) | Explicit 12-vertex integer witness `f374225IntPoint`, 4D algebraic primitives (`dot4`, `det4`, `cross4`, `orient5`), and sorted `Finset` extraction lemmas |
| [`FirschingPolytopality/Combinatorics.lean`](FirschingPolytopality/Combinatorics.lean) | Kernel verification of the 54 facets, 66 edges, 108 degree-2 ridges, and connected dual facet-ridge graph |
| [`FirschingPolytopality/ConvexGeometry.lean`](FirschingPolytopality/ConvexGeometry.lean) | General 4D `Matrix.det` bridge, affine independence, full dimensionality, normal scaling uniqueness, facet intersection, and extreme-point lemmas |
| [`FirschingPolytopality/Realization.lean`](FirschingPolytopality/Realization.lean) | Single-pass kernel check over all 495 four-tuples and complete polytopal realization and supporting-hyperplane classification theorems |
| [`FirschingPolytopality/Main.lean`](FirschingPolytopality/Main.lean) | Public compared headline theorems (`firsching_f374225_polytopal`, `f374225_combinatorial_pseudomanifold`) and explicit-witness theorem (`f374225Point_realizes_f374225`) |
| [`comparator.json`](comparator.json) | Palomar Comparator configuration |
| [`formalization.yaml`](formalization.yaml) | Structured formalization metadata (v0.4) |

## Verification

Build the full library and run Palomar Comparator locally (requires Lean `v4.35.0` and `bwrap`):

```bash
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

## License

MIT — see [`LICENSE`](LICENSE).
