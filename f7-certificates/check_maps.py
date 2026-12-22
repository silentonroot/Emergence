#!/usr/bin/env python3
"""Check the certificate maps directly, without Lean.

For a map f at scale k this tests, over the whole cube {0,1}^20:
  * the 8 pinned vectors: f(word(p)) = k * pin(p);
  * all 25,165,824 bounds: 0 <= f(x)_j <= k * beta_j;
  * all 10,485,760 edges: sum_j |f(x)_j - f(x with bit i flipped)_j| <= k * alpha_i.
The edge bounds give the bound for every pair of words by the triangle inequality.
Each map is then corrupted in three ways, and the check must reject every corrupted copy.

This is a convenience check. The proof is the Lean build run by `verify.sh`.
"""
import sys

import numpy as np

import f7_data as f7
import maps


def failure(f: np.ndarray, k: int) -> str | None:
    """Describe the first violated condition, or return None if every condition holds."""
    for party in f7.PARTIES:
        if f[f7.word(party)].tolist() != [k * v for v in f7.pin(party)]:
            return f"pin {party}"
    if f.min() < 0 or (f > k * np.array(f7.BETA, np.int32)).any():
        return "bound"
    # Entries are at most 4k < 2^22, so 24 differences sum to less than 2^27.
    for i, alpha in enumerate(f7.ALPHA):
        pairs = f.reshape(-1, 2, 1 << i, 24)
        if (np.abs(pairs[:, 0] - pairs[:, 1]).sum(-1, dtype=np.int32) > k * alpha).any():
            return f"edge on input {i}"
    return None


def main() -> None:
    for name in sys.argv[1:] or maps.INDEX:
        f, info = maps.load(name)
        k = info["scale"]
        if (bad := failure(f, k)) is not None:
            sys.exit(f"{name}: FAILED at {bad}")
        controls = {"edge": (1, 0, 1), "pin": (0, 0, 1), "bound": (maps.WORDS - 1, 23, 2 * k + 1)}
        for kind, (word, output, change) in controls.items():
            g = f.copy()
            g[word, output] = g[word, output] + change if kind != "bound" else change
            if not (failure(g, k) or "").startswith(kind):
                sys.exit(f"{name}: corrupted {kind} was not reported as such")
        print(f"{name}: scale {k}, 8 pins, {f.size:,} bounds, {10 * maps.WORDS:,} edges ok; "
              "3 corrupted copies rejected", flush=True)


if __name__ == "__main__":
    main()
