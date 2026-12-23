# A scale-one contraction map for $F_7$ on the full cube

This directory holds an integer contraction map for the seven-party inequality $F_7$ with its
printed coefficients, and the tools that turn it into a Lean proof of:

```lean
theorem F7Cert.scale_1 : Nonempty (FullAt 1)
```

`FullAt n` is the type of contraction maps for $F_7$ at scale $n$ on the whole cube. Such a map $f$
assigns 24 nonnegative integers to each word $x \in \lbrace 0,1\rbrace^{20}$ and satisfies:

- **Pins:** at the word of each of the 7 parties and the purifier, $f$ takes $n$ times the output
  vector prescribed by the inequality.
- **Bounds:** $f(x)_j \le n\beta_j$ for each of the 24 outputs.
- **Contraction:** $\sum_j |f(x)_j - f(y)_j| \le n \sum_i \alpha_i |x_i - y_i|$ for all words $x, y$.
  By the triangle inequality it is enough to check pairs that differ in one bit.

Multiples of the map give every other scale. `proofs/F7Cert.lean` also shows that maps with a
symmetry of order 2, of order 3, or with both exist exactly at the multiples of 2, 3 and 6.

## Run it

You need [elan](https://github.com/leanprover/elan), Python 3.10 or later with numpy, and the
Mathlib cache (`cd proofs && lake exe cache get`).

```bash
./f7-certificates/verify.sh
```

The script does the following, and stops at the first failure:

1. checks the map directly in Python, and checks that corrupted copies are rejected;
2. writes 43 Lean modules (about 47 MB) to `proofs/F7Cert/` and compares them with
   `SOURCES.sha256`;
3. builds them together with `proofs/F7Cert.lean`;
4. replays all 44 modules through Lean's kernel checker (`LeanChecker`);
5. checks that nothing depends on an axiom other than `propext`, `Classical.choice` and
   `Quot.sound`.

In a fresh clone, with Mathlib already downloaded, the full run took 10 minutes on 3 CPU cores (8 to
build, 2 to replay). It needs about 3 GB of memory and 250 MB of disk space for the build output.

## What has to be trusted

The Lean kernel, and the definitions in `proofs/Emergence/Counts.lean`, `F7.lean` and
`F7Table.lean`. The Python code and the map need no trust: Lean checks every pin, bound and edge
again. The generated modules use `rfl` and `decide`, not `native_decide`.

## The map

`maps/scale1.xz` was found by a computer search. Every map can be brought into a normal form
(`Emergence.FoldingNormalForm`), in which only 3,053 output vectors are possible. The search
removed vectors that fit no neighbour, then fixed one word after another, and used values of
earlier maps to decide what to try first. The search code is not included, because the map can be
checked without it. The file format is described in `maps.py`, and `maps/maps.json` lists the
hashes.

Version 0.2.0 of this repository had maps at scales 4, 894 and 966,117. The new map replaces them.

## Files

| File | Purpose |
|---|---|
| `verify.sh` | Runs the whole check |
| `f7_data.py` | The inequality $F_7$ |
| `maps.py` | Reads and writes the compressed map |
| `check_maps.py` | Direct check in Python, without Lean |
| `emit_lean.py` | Writes the Lean modules |
| `SOURCES.sha256` | Hashes of the generated Lean modules |
| `../proofs/F7Cert.lean` | The final theorems |
| `../proofs/AuditF7Cert.lean` | The axiom audit |
