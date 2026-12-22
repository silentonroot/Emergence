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
  1,214 named declarations ([DECLARATIONS.md](DECLARATIONS.md)). Only the standard ones are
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
  explicit hypothesis. The maps that discharge those hypotheses for $F_7$ are in
  [`f7-certificates/`](f7-certificates/README.md), with a script that turns them into Lean
  modules and checks them.
- **AI assistance.** This work was done with substantial help from AI assistants. The author is
  responsible for its content. That is why every claim here is required to pass the Lean kernel.
- **Module names** such as `Phase52…`, `Consolidation01…` and `Compound01…` record the order in
  which the work was done, not its mathematical content. The `OmegaStage*` modules come from an
  earlier exploratory line of work. They contain general lemmas in algebra, linear programming
  and combinatorics, are included because other modules import them, and make no physical
  claims.

## Contraction maps for $F_7$ at every large scale

`F7Cert.all_scales_from_967008` states that $F_7$ has an integer contraction map on the whole cube
$\lbrace 0,1\rbrace^{20}$ at **every scale $n \ge 967{,}008$**. There are no hypotheses.
`F7Cert.common_divisor_eq_one` states that the scales with such a map have no common divisor
above 1. This contrasts with symmetric maps for $F_7$, whose scales must be divisible by 2, 3 or 6
depending on the symmetry (see the table below).

The proof uses explicit maps at scales 4, 894 and 966,117. Sums of maps give every other scale in
the range. Existence at scale 4 is not new here: the construction is from the Zenodo record
[10.5281/zenodo.24752793](https://doi.org/10.5281/zenodo.24752793), reimplemented for this
repository.

**Still open:** the least positive scale of a full-cube map (it is 1, 2, 3 or 4), in particular
whether scale 1 is possible, and the exact point from which every scale works. The bound 967,008
is what these three maps give. Nothing here suggests that it is sharp.

The Lean source for these maps is about 360 MB, so it is generated rather than stored. To check it:

```bash
cd proofs && lake exe cache get && cd ..
./f7-certificates/verify.sh
```

## Selected results

Each entry names a declaration you can open and check. The informal summaries are the author's.
Where a summary and the Lean statement disagree, the Lean statement is authoritative.

| Topic | Informal summary | Declaration(s) |
|---|---|---|
| Integer scales from validity | An inequality is valid on all RT graphs iff it has an integer count-map certificate at some positive scale (via Farkas duality; compare Grimaldi–Headrick–Hubeny–Shteyner 2026 on real contraction maps) | `Emergence.DirectFarkasCompleteness.graphValid_iff_exists_pos_countsCert` |
| Semigroups as spectra | For any finite list of generators $g_i \ge 2$, which may share a common factor, an explicit valid, superbalanced inequality $\widehat Q$ has full-cube spectrum exactly the submonoid $\langle g_1,\dots,g_r\rangle$ of $\mathbb N$; for example $\langle 2,3\rangle$. The constructions are MMI-implied, not facets. | `Emergence.UniversalSemigroupSpectrum.{qHat_full_spectrum, qHat_valid, qHat_superbalanced, qHat_2_3_spectrum}` |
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

On 3 CPU cores, the first build took 51 minutes and the replay 27 minutes. The axiom audit takes
less than a minute. Peak memory was about 17 GB.
Set `EMERGENCE_REPLAY_JOBS` to change how many replays run in parallel.

The $F_7$ maps at scales 4, 894 and 966,117 are checked separately, by `f7-certificates/verify.sh`.

## Sources

- N. Bao, S. Nezami, H. Ooguri, B. Stoica, J. Sully, M. Walter, *The holographic entropy cone*, JHEP 09 (2015) 130, arXiv:1505.07839.
- S. Hernández-Cuenca, *Holographic entropy cone for five regions*, Phys. Rev. D 100 (2019) 026004, arXiv:1903.09148.
- D. Avis, S. Hernández-Cuenca, *On the foundations and extremal structure of the holographic entropy cone*, Discrete Appl. Math. 328 (2023) 16–39, arXiv:2102.07535.
- N. Bao, J. Naskar, *Properties of the contraction map for holographic entanglement entropy inequalities*, JHEP 06 (2024) 039, arXiv:2403.13283.
- S. Hernández-Cuenca, V. E. Hubeny, F. Jia, *Holographic entropy inequalities and multipartite entanglement*, JHEP 08 (2024) 238, arXiv:2309.06296. Its ancillary file `HEIvectors.txt` is the six-party list used above.
- G. Grimaldi, M. Headrick, V. E. Hubeny, P. Shteyner, *Real contraction maps and holographic entropy inequalities*, arXiv:2612.19239 (2026).
- A. Hippeläinen, *Holographic entropy inequalities without unscaled contraction proofs*, hexagonmath.org 2611.00252v1 (2026). This is the source of the $F_7$ inequality encoded in `Emergence.F7Table`. It is an unrefereed preprint, used as a source of definitions and of the tables listed in [NOTICE](NOTICE).
- Anonymous, *Extending contraction proofs of holographic entropy inequalities*, Zenodo (2026), doi:10.5281/zenodo.24752793. This is the source of the scale-4 construction for $F_7$. It is unrefereed.

## Citing

See [CITATION.cff](CITATION.cff).
