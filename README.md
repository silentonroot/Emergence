# Emergence

**Lean 4 formalization of integer contraction maps for holographic entropy inequalities**

Author: Terrance Martin · License: Apache-2.0 · Lean `v4.36.0` · Mathlib `v4.36.0`

This repository is a machine-checked library about the *contraction-map* method of proving
holographic entropy inequalities (HEIs) for the static Ryu–Takayanagi entropy cone. Its focus is
**which integer scales** admit a contraction certificate. We call that set the inequality's
*contraction spectrum*. The library covers how symmetry constrains that spectrum, how it relates
to rational and real contraction maps, and concrete cases such as the 7-party inequality
$F_7$.

## Read this first: what this repository does and does not claim

- **Every proof is checked by the Lean kernel.** `proofs/Audit.lean` prints the axioms used by
  1,250 named declarations ([DECLARATIONS.md](DECLARATIONS.md)). Only the standard ones are
  allowed: `propext`, `Classical.choice`, `Quot.sound`. The library has no `sorry`, no custom
  axioms and no `native_decide`. `proofs/verify.sh` also replays every module through Lean's
  independent kernel checker (`LeanChecker`). `proofs/test-audit.sh` checks that the audit
  rejects a planted axiom and a planted `sorry`.
- **Checked by Lean is not the same as reviewed.** Lean guarantees that each formal statement
  follows from its hypotheses. It does not guarantee that the statement is the right
  formalization of an informal claim, or that the result is new. **No external expert has
  reviewed these statements yet, and no priority is claimed here.** Some results formalize known
  theorems from the literature below. Write-ups with precise statements and attributions will be
  posted separately.
- **The main library assumes no external data.** Where a theorem in `proofs/Emergence/` needs a
  large computed certificate, such as a full-cube map for $F_7$, it takes that certificate as an
  explicit hypothesis. A map for $F_7$ is in [`f7-certificates/`](f7-certificates/README.md), with
  a script that turns it into Lean modules and checks them.
- **AI assistance.** This work was done with substantial help from AI assistants. The author is
  responsible for its content. That is why every claim here is required to pass the Lean kernel.
- **Older conditional results about $F_7$.** Several modules (`Phase51…` to `Phase57…`, `Compound01…`)
  contain statements about $F_7$ that were proved before the scale-one map was known. They are correct as
  stated, but some of their premises, for example that every scale is a multiple of 4, are now known to
  be false for the unrestricted problem.
- **Module names** such as `Phase52…`, `Consolidation01…` and `Compound01…` record the order in
  which the work was done, not its mathematical content. The `OmegaStage*` modules come from an
  earlier exploratory line of work. They contain general lemmas in algebra, linear programming
  and combinatorics, are included because other modules import them, and make no physical
  claims.

## A scale-one contraction map for $F_7$

`F7Cert.scale_1` states that $F_7$ has an integer contraction map with its **printed coefficients** on
the whole cube $\lbrace 0,1\rbrace^{20}$. There are no hypotheses. So every scale has such a map
(`F7Cert.every_scale`), and the least positive scale is 1 (`F7Cert.least_positive_scale`).

What was known before: $F_7$ is a valid inequality and has a scale-one map on its realizable words, which
are 11,046 of the $2^{20}$ words. Both are due to Hippeläinen (2026), who stated the full-cube case as open.
On the full cube, the smallest scale we found in the literature is 4
([10.5281/zenodo.24752793](https://doi.org/10.5281/zenodo.24752793)). So validity of $F_7$ is not new here.
This repository adds the scale-one map on the full cube.

The map is a table with $2^{20}$ rows, not a formula, and we have no explanation for it. The Lean source
for it is about 47 MB, so it is generated rather than stored. To check it:

```bash
cd proofs && lake exe cache get && cd ..
./f7-certificates/verify.sh
```

## When does a map on realizable words extend to the full cube?

Only some words of the cube can occur in a graph. A map on these *realizable* words already proves the
inequality. Does it always come with a map on the full cube at the same scale?

- **Yes, if no three right-hand regions cross pairwise** and the inequality is balanced modulo two (or
  the scale is even). This holds for any number of parties and terms and for all weights
  (`Emergence.CrossingWidth.cert_iff_full`). Two regions cross if they overlap and neither contains the
  other. In this class the required values at the parties decide everything: a map exists as soon as they
  are compatible (`scale_one_of_crossing_width_two`). The general extension property holds exactly under
  the crossing condition (`extension_iff_noFreeTriple`). The class is small, and $F_7$ is not in it.
- **No in general.** A valid inequality with left weights 1, 2, 1, 1, 1 and three right-hand terms has a
  scale-one map on its realizable words and none on the full cube
  (`Emergence.ExtensionFailure.same_scale_extension_fails`). The example is Proposition 5.1 of
  [10.5281/zenodo.24752793](https://doi.org/10.5281/zenodo.24752793), proved here again. A second example
  with a fourth term shows that even parity does not help
  (`same_scale_extension_fails_parity_balanced`).
- **Open for balanced inequalities**, such as $F_7$. An inequality is balanced if every party has the same
  total coefficient on both sides. Neither example is balanced.

The positive part follows quickly from known results on median graphs (see the survey of Bandelt and Chepoi,
and Chandgotia, Pak and Tassy). Its condition is the one in the locking theorem of Karzanov and Lomonosov,
which Headrick, Held and Herman applied to holographic inequalities. We make no priority claim.

## Selected results

Each entry names a declaration you can open and check. The informal summaries are the author's.
Where a summary and the Lean statement disagree, the Lean statement is authoritative.

| Topic | Informal summary | Declaration(s) |
|---|---|---|
| Integer scales from validity | An inequality is valid on all RT graphs iff it has an integer count-map certificate at some positive scale (via Farkas duality; compare Grimaldi–Headrick–Hubeny–Shteyner 2026 on real contraction maps) | `Emergence.DirectFarkasCompleteness.graphValid_iff_exists_pos_countsCert` |
| Semigroups as spectra | For any finite list of generators $g_i \ge 2$, which may share a common factor, an explicit valid, superbalanced inequality $\widehat Q$ has full-cube spectrum exactly the submonoid $\langle g_1,\dots,g_r\rangle$ of $\mathbb N$; for example $\langle 2,3\rangle$. The constructions are MMI-implied, not facets. | `Emergence.UniversalSemigroupSpectrum.{qHat_full_spectrum, qHat_valid, qHat_superbalanced, qHat_2_3_spectrum}` |
| Folding normal form | Every certificate can be changed so that disjoint outputs are never both positive, and a positive output forces every strictly larger output to its maximum. If the inequality is balanced modulo two, the total parity can also be made even at every word. | `Emergence.FoldingNormalForm.{exists_cert_iff_exists_normal, exists_cert_iff_exists_normal_even}` |
| Extension without three crossing outputs | If no three outputs cross pairwise, a partial map in normal form with matching parity, given on any set of words, extends to the full cube at the same scale and keeps every given value | `Emergence.CrossingWidth.{partial_extension, full_cert_of_pinLipschitz, cert_iff_full}` |
| Extension can fail | Valid inequalities with a scale-one map on realizable words and none on the full cube | `Emergence.ExtensionFailure.{same_scale_extension_fails, same_scale_extension_fails_parity_balanced}` |
| Symmetry forces divisibility for $F_7$ | Every $C_3$-equivariant certificate has $3 \mid k$; every $S_3$-equivariant one has $6 \mid k$; every $\mathbb Z_2$-equivariant one has $2 \mid k$ | `Emergence.F7.{three_dvd_of_equivariant, six_dvd_of_equivariant}`, `Emergence.Phase49Backlog.f7_two_dvd_of_z2_equivariant` |
| Lemma: coprime period transfer | If a symmetry of order $h$ maps scales $k \mapsto hk$, forces $h \mid m$, and $\gcd(h,q)=1$, then the equivariant period is $q_H = h \cdot q$. Applied to $F_7$, assuming a scale-4 certificate as a hypothesis. | `Emergence.Phase51ArithmeticCompletion.{coprime_subgroup_period_transfer, f7_c3_period_eq_three_mul}` |
| Lemma: span-lattice period identity | An explicit zero-height shift identifies the period of the active-direction cone, together with a 3-dimensional counterexample showing that lattice compatibility is needed | `Emergence.Phase52IntegralLifting.{lattice_inter_span_eq_diff, lattice_incompat_counterexample}` |
| Single-bit criterion | On the weighted Boolean cube, membership in the active-direction cone is equivalent to explicit inequalities on single-bit edges | `Emergence.Consolidation01Closures.c3_active_dir_iff_single_bit_edges`, `…f7_c3_single_bit_active_height_end_to_end` |
| $S_3$ lifting obstruction | An 8-point $S_3$-metric example has compatible $C_2$ and $C_3$ equivariant certificates but no scale-1 integer map | `Emergence.Consolidation01Closures.fh01_torsion_free_s3_global_obstruction_complete` |
| Integer rigidity | A balanced 4-party inequality has certificates at $k=1$ and $k=2$, but one cube edge is tight in every scale-1 certificate and slack at scale 2 | `Emergence.Phase52IntegralLifting.fh02_balanced_purifier_pinned_hei_integer_rigidity` |
| An extreme ray via an RT graph | An 8-vertex RT graph realizing the lifted 5-party ray 9 of Hernández-Cuenca (2019), which saturates $F_7$ and is extreme in $\mathrm{SAC}_7$. The ray and its lift are known; compare Avis–Hernández-Cuenca, Proposition 5. | `Emergence.Consolidation01Closures.{r5_extreme_in_sac7_real, r5_extreme_in_rt_graphs7_nnreal}` |
| Local and collapse spectra | The scales at which chosen edges of a pinned system can be collapsed, and the gaps that symmetry forces; see the module documentation | `Emergence.Compound01Recombination.*` |
| Exact period of a collapse complex | Record, for each scale, which sets of marked edges can be collapsed together. The eventual periods of this record are exactly the multiples of the lcm of the gcds of the individual spectra. | `Emergence.Phase57HigherOrderCompatibility.marked_complex_sharp_period_iff_lcm_dvd` |
| Obstructions of any order | For every $r \ge 2$, a pinned system with $r$ marked edges in which the full set collapses only at even scales, while leaving out any one edge makes every positive scale possible | `Emergence.Phase57HigherOrderCompatibility.{star_family_P_full_collapse_iff_even, star_family_proper_subset_all_scales}` |
| Rigid edges in the odd cyclic family | For every $k \ge 1$, each real scale-1 contraction map for the cyclic inequality on $2k+1$ regions preserves the length of every cube edge. The map itself need not be unique: there are at least two for five regions. | `Emergence.Phase57HigherOrderCompatibility.{odd_cyclic_I2k1_universal_edge_isometry, i5_edge_isometric_nonunique_witness}` |
| Hypercube rigidity | For $d \ge 4$, a map from the $d$-cube to $[0,1]^d$ that does not stretch edges and fixes every nonzero vertex of even weight is the identity on all vertices | `Emergence.Phase57HigherOrderCompatibility.hypercube_even_pins_minus_one_d_ge_4_full_cube_unique_and_isometric` |
| A six-party facet, checked in Lean | Line 14 of the six-party list of Hernández-Cuenca, Hubeny and Jia, a known facet: validity on all RT graphs, 62 independent graph entropy vectors on the face, and one more off it | `Emergence.Phase57HigherOrderCompatibility.n6_line14_complete_facet_certificate` |

## Verify it yourself

Install [elan](https://github.com/leanprover/elan). The pinned toolchain is chosen automatically
from `proofs/lean-toolchain`.

```bash
cd proofs
lake exe cache get    # download prebuilt Mathlib
lake build            # build the library
./verify.sh           # build, replay every module through LeanChecker, audit axioms
./test-audit.sh       # check that the audit rejects a planted axiom and a planted sorry
```

On 3 CPU cores, a first build takes about 50 minutes and the replay, two modules at a time, 40 minutes. The
axiom audit takes less than a minute. Peak memory was about 17 GB with three replays at a time and 12 GB with two.
Set `EMERGENCE_REPLAY_JOBS` to change how many replays run in parallel.

The $F_7$ map is checked separately, by `f7-certificates/verify.sh`.

## Sources

- N. Bao, S. Nezami, H. Ooguri, B. Stoica, J. Sully, M. Walter, *The holographic entropy cone*, JHEP 09 (2015) 130, arXiv:1505.07839.
- S. Hernández-Cuenca, *Holographic entropy cone for five regions*, Phys. Rev. D 100 (2019) 026004, arXiv:1903.09148.
- D. Avis, S. Hernández-Cuenca, *On the foundations and extremal structure of the holographic entropy cone*, Discrete Appl. Math. 328 (2023) 16–39, arXiv:2102.07535.
- N. Bao, J. Naskar, *Properties of the contraction map for holographic entanglement entropy inequalities*, JHEP 06 (2024) 039, arXiv:2403.13283.
- S. Hernández-Cuenca, V. E. Hubeny, F. Jia, *Holographic entropy inequalities and multipartite entanglement*, JHEP 08 (2024) 238, arXiv:2309.06296. Its ancillary file `HEIvectors.txt` is the six-party list used above.
- G. Grimaldi, M. Headrick, V. E. Hubeny, P. Shteyner, *Real contraction maps and holographic entropy inequalities*, arXiv:2612.19239 (2026).
- A. Hippeläinen, *Holographic entropy inequalities without unscaled contraction proofs*, hexagonmath.org 2611.00252v1 (2026). This is the source of the $F_7$ inequality encoded in `Emergence.F7Table`. It is an unrefereed preprint, used as a source of definitions and of the tables listed in [NOTICE](NOTICE).
- Anonymous, *Extending contraction proofs of holographic entropy inequalities*, Zenodo (2026), doi:10.5281/zenodo.24752793. This is the source of the first extension example above and of the earlier bound for $F_7$. It is unrefereed and AI-assisted.
- H.-J. Bandelt, V. Chepoi, *Metric graph theory and geometry: a survey*, Contemp. Math. 453 (2008) 49–86.
- N. Chandgotia, I. Pak, M. Tassy, *Kirszbraun-type theorems for graphs*, J. Combin. Theory Ser. B 137 (2019) 10–24, arXiv:1710.11007.
- M. Headrick, J. Held, J. Herman, *Crossing versus locking: bit threads and continuum multiflows*, arXiv:2008.03197. It uses the condition of Karzanov and Lomonosov for right-hand sides of holographic inequalities.

## Citing

See [CITATION.cff](CITATION.cff).
