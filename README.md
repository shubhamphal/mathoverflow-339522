# Obstructions, Universal Trivalent Thresholds, and Positive Realizations for One-Relator Circle Packing (MathOverflow 339522)

Complete, self-contained Lean 4 (`leanprover/lean4:v4.35.0-rc2`, Mathlib
`v4.35.0-rc2`) negative resolution and structural theory of
[MathOverflow question 339522](https://mathoverflow.net/questions/339522)
(*"Is there a one-relator circle-packing theorem?"*, posed by `seldom seen` on
August 30, 2019; last edited September 13, 2026), accompanied by a concise AMS
LaTeX paper in [`paper/mathoverflow_339522.tex`](paper/mathoverflow_339522.tex)
(compiled to [`paper/mathoverflow_339522.pdf`](paper/mathoverflow_339522.pdf)).

## Mathematical summary

Given a one-relator presentation complex $X_w = R_n \cup_w D^2$ with $w$
cyclically reduced of length $L \ge 1$, suppressing all valence-$2$ vertices in
any reduced disk diagram $E \to X_w$ (except one on a single-cell loop disk)
yields a finite connected simply-connected planar $2$-complex $K$ without
valence-$2$ vertices, without internal valence-$1$ vertices, and---by
Weinbaum's subword theorem---with every bounded $2$-cell closure an embedded
closed $2$-cell (`PlanarDiskComplex.IsWeinbaumDiskShape`). MathOverflow 339522
asks whether every such $K$ arises from some reduced one-relator disk diagram.

1. **Subdivision equivalence and cubic Farkas counterexample
   (`elementarySubdivision_iff_realizable`,
   `isEqualPerimeterAdmissible_iff_no_farkas`,
   `cubicPolyhedral_perimeter_counterexample`).** Edge-weighted reduced
   realizations (`OneRelatorRealization`) are equivalent to valence-$2$
   combinatorial edge-subdivisions carrying unit-edge reduced diagrams.
   Positive integer equal-perimeter admissibility is characterized by
   homogeneous Farkas duality and already fails on a $24$-vertex, $36$-edge,
   $13$-face cubic simple vertex-$3$-connected Steinitz polyhedral disk $K_{24}$.
2. **Exact universal trivalent-vertex threshold and orientation separation
   (`trivalent_vertex_exact_lower_bound`, `trivalent_vertex_exact_sharpness`,
   `trivalent_cooriented_spoke_sum_bound`,
   `trivalent_mixed_spoke_sum_separation`).** Across all free-group ranks and
   all cyclically reduced relators (primitive or proper power), every interior
   trivalent vertex with minimum incident spoke length $m \ge 1$ forces
   $L \ge L_{\min}(m)$, where $L_{\min}(m) = 3m + 2$ for $m \in \{1, 2, 3\}$
   and $L_{\min}(m) = 3m + 3$ for all $m \ge 4$, attained for every $m \ge 1$
   on the tetrahedral disk over $2$-generator primitive relators. Co-oriented
   trivalent vertices satisfy $x + y + z + 2 \le L$, whereas mixed-orientation
   tetrahedral realizations over $a^k b a^{-k} b^2 a^k b a^{-k} b$ ($L = 4k + 5$)
   achieve spoke lengths $(2k + 1, k, 2k + 3)$ with $4(x + y + z) = 5L - 9$.
3. **Beyond-perimeter Steinitz $3$-polytope disproof
   (`beyondPerimeter_steinitz_infinite_family`, `not_mathoverflow_339522`).**
   For every $M \ge 6$, the buffered stellated ladder $\mathcal{L}_M$ with
   $(V, E, F) = (8M + 4, 17M + 6, 9M + 3)$ (`(52, 108, 57)` at $M = 6$) is
   Weinbaum-admissible, simple, and vertex-$3$-connected, and admits an
   explicit positive integer equal-perimeter weighting of perimeter $12M + 1$,
   yet admits no reduced one-relator realization over any rank or relator.
4. **Positive realizations and positive-relator dichotomy
   (`singleInternalArc_twoGenerator_realizable`,
   `wheelDisk_twoGenerator_realizable`,
   `arbitraryInteriorDepth_polyhedral_realizable`,
   `positiveRelator_bipartiteDual_dichotomy`).** Every single-internal-arc
   Weinbaum disk (including every wheel disk $W_N$, $N \ge 3$) is co-oriented
   realizable over a $2$-generator primitive relator; corner-rounded grid disks
   $\mathcal{G}_k$ achieve arbitrary interior dual depth $k \ge 1$ on simple
   $3$-connected polyhedral disks over $a b a^{-1} b^{-1}$ ($L = 4$); and
   positive-relator realizability forces a bipartite bounded dual (excluding
   $W_{2k + 3}$), while the octahedral disk $\mathcal{O}$ is realized over the
   $8$-letter positive primitive relator $a^2 b a b a^2 b$.

## Key declarations in `Mathoverflow339522.lean`

All declarations live in namespace `Mathoverflow339522` inside
[`Mathoverflow339522.lean`](Mathoverflow339522.lean) (`9409` lines; `0` `sorry`,
`0` custom axioms, `0` `decide`/`native_decide`, `0` heartbeat overrides;
standard axioms `propext`, `Classical.choice`, `Quot.sound` only).

| Declaration | Kind | Line | Role |
| :--- | :--- | ---: | :--- |
| `PlanarDiskComplex` | `structure` | `#L76` | Finite connected genus-zero planar disk combinatorial map |
| `PlanarDiskComplex.IsWeinbaumDiskShape` | `structure` | `#L139` | Weinbaum disk-shape conditions from MathOverflow 339522 |
| `PlanarDiskComplex.IsSimple3ConnectedPolyhedral` | `structure` | `#L161` | Simple vertex-$3$-connected Steinitz polyhedral disk |
| `OneRelatorRealization` | `structure` | `#L216` | Reduced one-relator disk-diagram realization |
| `ElementaryOneRelatorDiagram` | `structure` | `#L270` | Unsubdivided unit-edge reduced one-relator diagram |
| `IsEdgeSubdivision` | `structure` | `#L301` | Combinatorial valence-$2$ edge-subdivision $K \leadsto E$ |
| `EqualPerimeterWeighting` | `structure` | `#L343` | Positive integer equal-perimeter edge weighting |
| `PlanarDiskComplex.HasFarkasPerimeterObstruction` | `def` | `#L366` | Zero-mean Farkas face-weight obstruction |
| `trivalentMinRelatorLength` | `def` | `#L392` | Universal threshold $L_{\min}(m)$ ($3m + 2$ or $3m + 3$) |
| `elementarySubdivision_iff_realizable` | `theorem` | `#L9148` | Equivalence with unit-edge valence-$2$ subdivisions |
| `isEqualPerimeterAdmissible_iff_no_farkas` | `theorem` | `#L9165` | Homogeneous Farkas equal-perimeter characterization |
| `cubicPolyhedral_perimeter_counterexample` | `theorem` | `#L9181` | Cubic $(24, 36, 13)$ Steinitz Farkas counterexample $K_{24}$ |
| `trivalent_vertex_exact_lower_bound` | `theorem` | `#L9201` | Universal trivalent lower bound $L \ge L_{\min}(m)$ |
| `trivalent_vertex_exact_sharpness` | `theorem` | `#L9220` | All-$m$ $2$-generator primitive tetrahedral sharpness |
| `trivalent_cooriented_spoke_sum_bound` | `theorem` | `#L9245` | Co-oriented trivalent bound $x + y + z + 2 \le L$ |
| `trivalent_mixed_spoke_sum_separation` | `theorem` | `#L9266` | Mixed-orientation tetrahedral $4(x + y + z) = 5L - 9$ |
| `beyondPerimeter_steinitz_infinite_family` | `theorem` | `#L9291` | Infinite equal-perimeter Steinitz family $\mathcal{L}_M$ ($M \ge 6$) |
| `not_mathoverflow_339522` | `theorem` | `#L9311` | Negative resolution of MathOverflow 339522 |
| `singleInternalArc_twoGenerator_realizable` | `theorem` | `#L9331` | Single-internal-arc $2$-generator primitive realization |
| `wheelDisk_twoGenerator_realizable` | `theorem` | `#L9347` | All-$N$ wheel-disk $2$-generator primitive realization |
| `arbitraryInteriorDepth_polyhedral_realizable` | `theorem` | `#L9363` | Arbitrary interior dual depth $k \ge 1$ over $a b a^{-1} b^{-1}$ |
| `positiveRelator_bipartiteDual_dichotomy` | `theorem` | `#L9385` | Bipartite-dual necessity and positive octahedral realization |

## Repository layout

- `Mathoverflow339522.lean` (`9409` lines): complete Lean 4 proof and axiom audit.
- `Challenge.lean` (`621` lines), `Solution.lean` (`3` lines), `comparator.json`:
  independent kernel-level [`comparator`](https://github.com/leanprover/comparator) harness
  verifying all thirteen exported theorems against `{"propext", "Classical.choice", "Quot.sound"}`.
- `paper/mathoverflow_339522.tex`, `paper/mathoverflow_339522.pdf`: companion AMS LaTeX paper.
- `formalization.yaml`: Palomar `v0.4` metadata manifest.
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `docbuild/`: Lake and doc-gen4 configuration
  pinned to `leanprover/lean4:v4.35.0-rc2`.
- `scripts/`, `test/`, `.github/workflows/`: source hygiene, schema validation, comparator, and CI workflows.

## Building and verifying

```bash
lake exe cache get
lake build
./scripts/check-lean-sources.py
bundle exec ruby scripts/validate-formalization.rb formalization.yaml
bundle exec ruby test/validate_formalization_test.rb
./scripts/verify-comparator.sh
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](LICENSE)).
