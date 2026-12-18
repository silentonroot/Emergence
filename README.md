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
  1,133 named declarations ([DECLARATIONS.md](DECLARATIONS.md)). Only the standard ones are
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
- **Results that use computations outside Lean take them as explicit hypotheses.** An example is
  the full-cube scale-4 certificate for $F_7$. This repository does not contain those external
  certificates.
- **AI assistance.** This work was done with substantial help from AI assistants. The author is
  responsible for its content. That is why every claim here is required to pass the Lean kernel.
- **Module names** such as `Phase52…`, `Consolidation01…` and `Compound01…` record the order in
  which the work was done, not its mathematical content. The `OmegaStage*` modules come from an
  earlier exploratory line of work. They contain general lemmas in algebra, linear programming
  and combinatorics, are included because other modules import them, and make no physical
  claims.

## Selected results

Each entry names a declaration you can open and check. The informal summaries are the author's.
Where a summary and the Lean statement disagree, the Lean statement is authoritative.

| Topic | Informal summary | Declaration(s) |
|---|---|---|
| Integer scales from validity | An inequality is valid on all RT graphs iff it has an integer count-map certificate at some positive scale (via Farkas duality; compare Grimaldi–Headrick–Hubeny–Shteyner 2026 on real contraction maps) | `Emergence.DirectFarkasCompleteness.graphValid_iff_exists_pos_countsCert` |
| Every numerical semigroup is a spectrum | For generators $g_i \ge 2$, an explicit valid, superbalanced inequality $\widehat Q$ has full-cube spectrum exactly $\langle g_1,\dots,g_r\rangle$; for example $\langle 2,3\rangle$. The constructions are MMI-implied, not facets. | `Emergence.UniversalSemigroupSpectrum.{qHat_full_spectrum, qHat_valid, qHat_superbalanced, qHat_2_3_spectrum}` |
| Symmetry forces divisibility for $F_7$ | Every $C_3$-equivariant certificate has $3 \mid k$; every $S_3$-equivariant one has $6 \mid k$; every $\mathbb Z_2$-equivariant one has $2 \mid k$ | `Emergence.F7.{three_dvd_of_equivariant, six_dvd_of_equivariant}`, `Emergence.Phase49Backlog.f7_two_dvd_of_z2_equivariant` |
| Coprime period transfer | If a symmetry of order $h$ maps scales $k \mapsto hk$, forces $h \mid m$, and $\gcd(h,q)=1$, then the equivariant period is $q_H = h\,q$. Applied to $F_7$, assuming a scale-4 certificate as a hypothesis. | `Emergence.Phase51ArithmeticCompletion.{coprime_subgroup_period_transfer, f7_c3_period_eq_three_mul}` |
| Span-lattice period identity | An explicit zero-height shift identifies the period of the active-direction cone, together with a 3-dimensional counterexample showing that lattice compatibility is needed | `Emergence.Phase52IntegralLifting.{lattice_inter_span_eq_diff, lattice_incompat_counterexample}` |
| Single-bit criterion | On the weighted Boolean cube, membership in the active-direction cone is equivalent to explicit inequalities on single-bit edges | `Emergence.Consolidation01Closures.c3_active_dir_iff_single_bit_edges`, `…f7_c3_single_bit_active_height_end_to_end` |
| $S_3$ lifting obstruction | An 8-point $S_3$-metric example has compatible $C_2$ and $C_3$ equivariant certificates but no scale-1 integer map | `Emergence.Consolidation01Closures.fh01_torsion_free_s3_global_obstruction_complete` |
| Integer rigidity | A balanced 4-party inequality has certificates at $k=1$ and $k=2$, but one cube edge is tight in every scale-1 certificate and slack at scale 2 | `Emergence.Phase52IntegralLifting.fh02_balanced_purifier_pinned_hei_integer_rigidity` |
| An extreme ray via an RT graph | An 8-vertex RT graph realizing the lifted 5-party ray 9 of Hernández-Cuenca (2019), which saturates $F_7$ and is extreme in $\mathrm{SAC}_7$ | `Emergence.Consolidation01Closures.{r5_extreme_in_sac7_real, r5_extreme_in_rt_graphs7_nnreal}` |
| Recent results | Local spectra, collapse spectra, and symmetry gaps; see the module documentation | `Emergence.Compound01Recombination.*` |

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

The full `verify.sh` run took about 34 minutes on 3 CPU cores with roughly 15 GB of peak memory.
Set `EMERGENCE_REPLAY_JOBS` to change how many replays run in parallel.

## Sources

- N. Bao, S. Nezami, H. Ooguri, B. Stoica, J. Sully, M. Walter, *The holographic entropy cone*, JHEP 09 (2015) 130, arXiv:1505.07839.
- S. Hernández-Cuenca, *Holographic entropy cone for five regions*, Phys. Rev. D 100 (2019) 026004, arXiv:1903.09148.
- D. Avis, S. Hernández-Cuenca, *On the foundations and extremal structure of the holographic entropy cone*, Discrete Appl. Math. 328 (2023) 16–39, arXiv:2102.07535.
- G. Grimaldi, M. Headrick, V. E. Hubeny, P. Shteyner, *Real contraction maps and holographic entropy inequalities*, arXiv:2612.19239 (2026).
- A. Hippeläinen, *Holographic entropy inequalities without unscaled contraction proofs*, hexagonmath.org 2611.00252v1 (2026). This is the source of the $F_7$ inequality encoded in `Emergence.F7Table`. It is an unrefereed preprint, used only as a source of definitions.

## Citing

See [CITATION.cff](CITATION.cff).
