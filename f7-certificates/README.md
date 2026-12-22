# Full-cube contraction maps for $F_7$

This directory holds three integer contraction maps for the seven-party inequality $F_7$, and the
tools that turn them into a Lean proof of:

```lean
theorem F7Cert.all_scales_from_967008 (n : Nat) (hn : 967008 ≤ n) : Nonempty (FullAt n)
```

`FullAt n` is the type of contraction maps for $F_7$ at scale $n$ on the whole cube. Such a map $f$
assigns 24 nonnegative integers to each word $x \in \lbrace 0,1\rbrace^{20}$ and satisfies:

- **Pins:** at the word of each of the 7 parties and the purifier, $f$ takes $n$ times the output
  vector prescribed by the inequality.
- **Bounds:** $f(x)_j \le n\beta_j$ for each of the 24 outputs.
- **Contraction:** $\sum_j |f(x)_j - f(y)_j| \le n \sum_i \alpha_i |x_i - y_i|$ for all words $x, y$.
  By the triangle inequality it is enough to check pairs that differ in one bit.

## Run it

You need [elan](https://github.com/leanprover/elan), Python 3.10 or later with numpy, and the
Mathlib cache (`cd proofs && lake exe cache get`).

```bash
./f7-certificates/verify.sh
```

The script does the following, and stops at the first failure:

1. checks the maps directly in Python, and checks that corrupted copies are rejected;
2. writes 199 Lean modules (about 360 MB) to `proofs/F7Cert/` and compares them with
   `SOURCES.sha256`;
3. builds them together with `proofs/F7Cert.lean`;
4. replays all 200 modules through Lean's kernel checker (`LeanChecker`);
5. checks that nothing depends on an axiom other than `propext`, `Classical.choice` and
   `Quot.sound`.

The full run took 62 minutes on 3 CPU cores (52 to build, 10 to replay) with 5.7 GB of peak
memory. The build output takes about 1.4 GB of disk space.

## What has to be trusted

The Lean kernel, and the definitions in `proofs/Emergence/Counts.lean`, `F7.lean` and
`F7Table.lean`. The Python code and the maps need no trust: Lean checks every pin, bound and edge
again. The generated modules use `decide`, not `native_decide`.

## The maps

| File | Scale | Origin |
|---|---|---|
| `maps/scale4.xz` | 4 | Reimplementation of the construction in Zenodo record [10.5281/zenodo.24752793](https://doi.org/10.5281/zenodo.24752793), starting from Hippeläinen's table for $F_7$ on its realizable words |
| `maps/scale894.xz` | 894 | Computer search starting from other valid maps |
| `maps/scale966117.xz` | 966,117 | Computer search starting from other valid maps |

The search code is not included, because the maps can be checked without it. The file format is
described in `maps.py`, and `maps/maps.json` lists the hashes.

## From three maps to every large scale

The sum of maps at scales $a$ and $b$ is a map at scale $a+b$. The scales 0, 894, 966,117 and
966,117 + 894 = 967,011 cover the residues 0, 2, 1 and 3 modulo 4, and adding copies of the
scale-4 map fills in the rest of each residue class. The largest scale this misses is
967,011 − 4 = 967,007.

## Files

| File | Purpose |
|---|---|
| `verify.sh` | Runs the whole check |
| `f7_data.py` | The inequality $F_7$ |
| `maps.py` | Reads and writes the compressed maps |
| `check_maps.py` | Direct check in Python, without Lean |
| `emit_lean.py` | Writes the Lean modules |
| `SOURCES.sha256` | Hashes of the generated Lean modules |
| `../proofs/F7Cert.lean` | The final theorems |
| `../proofs/AuditF7Cert.lean` | The axiom audit |
