#!/usr/bin/env python3
"""Write the certificate maps as Lean modules `F7Cert.Scale<k>` under `proofs/F7Cert/`.

Each map is cut into blocks of 2^B consecutive words. A block stores its 24 output columns as 24
natural numbers, with one lane of bits + 7 bits per word, so `Emergence.F7PackedGen` can compare
a whole block of words with a few big-number operations that the Lean kernel evaluates.
  * `B<s>` holds 2^S_bits blocks and checks their bounds and the edges inside them.
  * `X<i>_<g>` checks edges on input i between different `B` modules.
  * `Scale<k>` assembles the pieces and proves `cert : Cert L R alpha beta Full k`.
Lean checks every condition again, so nothing here has to be trusted.
"""
import shutil
import sys
import time
from pathlib import Path

import numpy as np

import f7_data as f7
import maps

PROOFS = Path(__file__).resolve().parents[1] / "proofs"


def _pack_col(vals: list[int], stride: int) -> int:
    cur = vals
    shift = stride
    while len(cur) > 1:
        nxt = []
        n = len(cur)
        for i in range(0, n - 1, 2):
            nxt.append(cur[i] | (cur[i + 1] << shift))
        if n & 1:
            nxt.append(cur[-1])
        cur = nxt
        shift <<= 1
    return cur[0]


def pack_block(arr: np.ndarray, bits: int) -> list[str]:
    stride = bits + 7
    return [hex(_pack_col(arr[:, j].tolist(), stride)) for j in range(24)]


def emit_full(arr: np.ndarray, ns: str, height: int, bits: int, B: int, S_bits: int, out_proofs: Path):
    t0 = time.time()
    n_words = 1 << B
    num_blocks = 1 << (20 - B)
    S = 1 << S_bits
    num_shards = num_blocks // S
    assert arr.shape == (1 << 20, 24)
    assert int(arr.min()) >= 0 and int(arr.max()) < (1 << bits), (int(arr.min()), int(arr.max()), 1 << bits)

    em_dir = out_proofs / 'F7Cert'
    mod_dir = em_dir / ns
    if mod_dir.exists():
        shutil.rmtree(mod_dir)
    mod_dir.mkdir(parents=True, exist_ok=True)

    print(f'Emitting {ns}: height={height}, bits={bits}, B={B} (n={n_words}), '
          f'{num_blocks} blocks in {num_shards} shards of {S}...', flush=True)

    # 1. Emit block shards B00 .. B{num_shards-1}
    shard_names = []
    for s in range(num_shards):
        sname = f'B{s:02d}'
        shard_names.append(sname)
        lines = [
            'module',
            'public import Emergence.F7PackedGen',
            'import Mathlib.Tactic.FinCases',
            '@[expose] public section',
            f'namespace F7Cert.{ns}.{sname}',
            'open Emergence.F7PackedGen Emergence.F7 Emergence.Counts',
            'set_option maxHeartbeats 20000000',
            'set_option maxRecDepth 4096',
            f'abbrev k : ℕ := {height}',
            '',
        ]
        for r in range(S):
            q = s * S + r
            blk_hex = pack_block(arr[q * n_words : (q + 1) * n_words], bits)
            lines.append(f'def blk{r} : Block := ![\n' + ',\n'.join(blk_hex) + '\n]')
        lines.append('')
        lines.append(f'def block (r : Fin {S}) : Block := match r.val with')
        for r in range(S):
            lines.append(f'  | {r} => blk{r}')
        lines.append('  | _ => blk0')
        lines.append('')

        # Bounds per block
        for r in range(S):
            lines.append(f'theorem bounds_{r} (j : Fin 24) : boxOK {bits} {n_words} (k * beta j) (blk{r} j) = true := by')
            lines.append('  fin_cases j <;> rfl')
        lines.append(f'theorem bounds (r : Fin {S}) (j : Fin 24) : boxOK {bits} {n_words} (k * beta j) (block r j) = true := by')
        lines.append('  fin_cases r')
        for r in range(S):
            lines.append(f'  · exact bounds_{r} j')
        lines.append('')

        # Internal axes i < B
        for r in range(S):
            lines.append(f'theorem internal_{r} (i : Fin {B}) : '
                         f'selected {bits} {n_words} (k * alpha ⟨i.val, by omega⟩) '
                         f'(internalMaskFast {bits} {B} i.val) blk{r} (shift {bits} blk{r} (2 ^ i.val)) = true := by')
            lines.append('  fin_cases i <;> rfl')
        lines.append(f'theorem internal (r : Fin {S}) (i : Fin 20) (hi : i.val < {B}) : '
                     f'selected {bits} {n_words} (k * alpha i) '
                     f'(internalMaskFast {bits} {B} i.val) (block r) (shift {bits} (block r) (2 ^ i.val)) = true := by')
        lines.append('  fin_cases r')
        for r in range(S):
            lines.append(f'  · exact internal_{r} ⟨i.val, hi⟩')
        lines.append('')

        # Intra-shard crossing axes: B <= i < B + S_bits
        for j_ax in range(S_bits):
            ax = B + j_ax
            step = 1 << j_ax
            for r in range(S):
                if (r >> j_ax) & 1 == 0:
                    r2 = r + step
                    lines.append(f'theorem intra_{ax}_{r} : passes {bits} {n_words} (k * alpha ⟨{ax}, by decide⟩) blk{r} blk{r2} = true := by rfl')
            lines.append(f'theorem intra_{ax} (r : Fin {S}) (hr : r.val.testBit {j_ax} = false) '
                         f'(hlt : 2 ^ {j_ax} + r.val < {S}) : '
                         f'passes {bits} {n_words} (k * alpha ⟨{ax}, by decide⟩) '
                         f'(block r) (block ⟨2 ^ {j_ax} + r.val, hlt⟩) = true := by')
            lines.append('  fin_cases r')
            for r in range(S):
                if (r >> j_ax) & 1 == 0:
                    lines.append(f'  · exact intra_{ax}_{r}')
                else:
                    lines.append('  · exact absurd hr (by decide)')
        lines.append('')
        lines.append(f'end F7Cert.{ns}.{sname}')
        (mod_dir / f'{sname}.lean').write_text('\n'.join(lines) + '\n')

    # 2. Emit cross-shard modules for axes i in [B + S_bits, 19]
    cross_names = []
    # Pair shards for each high axis; pack up to 4 pairs (S>=16) or 8 pairs (S<16) per cross module
    pairs_per_mod = 4 if S >= 16 else max(1, min(8, num_shards // 2))
    for ax in range(B + S_bits, 20):
        s_bit = ax - B - S_bits
        s_step = 1 << s_bit
        pairs = [(s, s + s_step) for s in range(num_shards) if ((s >> s_bit) & 1) == 0]
        for g_idx in range(0, len(pairs), pairs_per_mod):
            chunk = pairs[g_idx : g_idx + pairs_per_mod]
            cname = f'X{ax}_{g_idx // pairs_per_mod:02d}'
            cross_names.append((cname, ax, chunk))
            needed_shards = sorted({s for pair in chunk for s in pair})
            lines = ['module', 'public import Emergence.F7PackedGen', 'import Mathlib.Tactic.FinCases']
            for s in needed_shards:
                lines.append(f'public import F7Cert.{ns}.B{s:02d}')
            lines += [
                '@[expose] public section',
                f'namespace F7Cert.{ns}.{cname}',
                'open Emergence.F7PackedGen Emergence.F7 Emergence.Counts',
                'set_option maxHeartbeats 20000000',
                f'abbrev k : ℕ := {height}',
                '',
            ]
            for s1, s2 in chunk:
                for r in range(S):
                    lines.append(
                        f'theorem cross_{s1}_{r} : passes {bits} {n_words} (k * alpha ⟨{ax}, by decide⟩) '
                        f'F7Cert.{ns}.B{s1:02d}.blk{r} F7Cert.{ns}.B{s2:02d}.blk{r} = true := by rfl'
                    )
                lines.append(
                    f'theorem cross_pair_{s1} (r : Fin {S}) : passes {bits} {n_words} (k * alpha ⟨{ax}, by decide⟩) '
                    f'(F7Cert.{ns}.B{s1:02d}.block r) (F7Cert.{ns}.B{s2:02d}.block r) = true := by'
                )
                lines.append('  fin_cases r')
                for r in range(S):
                    lines.append(f'  · exact cross_{s1}_{r}')
            lines.append(f'end F7Cert.{ns}.{cname}')
            (mod_dir / f'{cname}.lean').write_text('\n'.join(lines) + '\n')

    # 3. Emit Root module Emergence/<NS>.lean
    lines = ['module', 'public import Emergence.F7PackedGen', 'import Mathlib.Tactic.FinCases']
    for sname in shard_names:
        lines.append(f'public import F7Cert.{ns}.{sname}')
    for cname, _, _ in cross_names:
        lines.append(f'public import F7Cert.{ns}.{cname}')
    lines += [
        '@[expose] public section',
        f'namespace F7Cert.{ns}',
        'open Emergence.F7PackedGen Emergence.F7 Emergence.Counts Emergence.Weighted',
        'set_option maxHeartbeats 40000000',
        'set_option maxRecDepth 8192',
        f'set_option exponentiation.threshold {max(8192, n_words * 2)}',
        f'abbrev k : ℕ := {height}',
        '',
        f'def shardBlock (s : Fin {num_shards}) : Fin {S} → Block := match s.val with',
    ]
    for s in range(num_shards):
        lines.append(f'  | {s} => F7Cert.{ns}.B{s:02d}.block')
    lines.append(f'  | _ => F7Cert.{ns}.B00.block')
    lines += [
        '',
        f'def table (q : Fin {num_blocks}) : Block :=',
        f'  shardBlock ⟨q.val / {S}, by omega⟩ ⟨q.val % {S}, Nat.mod_lt _ (by decide)⟩',
        '',
        f'theorem table_bounds (q : Fin {num_blocks}) (j : Fin 24) :',
        f'    boxOK {bits} {n_words} (k * beta j) (table q j) = true := by',
        f'  suffices ∀ (s : Fin {num_shards}) (r : Fin {S}), boxOK {bits} {n_words} (k * beta j) (shardBlock s r j) = true from',
        f'    this ⟨q.val / {S}, by omega⟩ ⟨q.val % {S}, Nat.mod_lt _ (by decide)⟩',
        '  intro s r',
        '  fin_cases s',
    ]
    for s in range(num_shards):
        lines.append(f'  · exact F7Cert.{ns}.B{s:02d}.bounds r j')
    lines += [
        '',
        f'theorem table_internal (q : Fin {num_blocks}) (i : Fin 20) (hi : i.val < {B}) :',
        f'    selected {bits} {n_words} (k * alpha i) (internalMaskFast {bits} {B} i.val)',
        f'      (table q) (shift {bits} (table q) (2 ^ i.val)) = true := by',
        f'  suffices ∀ (s : Fin {num_shards}) (r : Fin {S}),',
        f'      selected {bits} {n_words} (k * alpha i) (internalMaskFast {bits} {B} i.val)',
        f'        (shardBlock s r) (shift {bits} (shardBlock s r) (2 ^ i.val)) = true from',
        f'    this ⟨q.val / {S}, by omega⟩ ⟨q.val % {S}, Nat.mod_lt _ (by decide)⟩',
        '  intro s r',
        '  fin_cases s',
    ]
    for s in range(num_shards):
        lines.append(f'  · exact F7Cert.{ns}.B{s:02d}.internal r i hi')
    lines.append('')
    # Build lookup from (ax, s1) -> cname for high axes
    cross_lookup = {}
    for cname, ax, chunk in cross_names:
        for s1, _ in chunk:
            cross_lookup[(ax, s1)] = cname

    # Emit one small helper lemma per crossing axis ax in [B, 19]
    for ax in range(B, 20):
        j_ax = ax - B
        lines.append(f'theorem table_crossing_{ax} (q : Fin {num_blocks}) '
                     f'(hq : q.val.testBit {j_ax} = false) '
                     f'(hlt : q.val + 2 ^ {j_ax} < {num_blocks}) : '
                     f'passes {bits} {n_words} (k * alpha ⟨{ax}, by decide⟩) '
                     f'(table q) (table ⟨q.val + 2 ^ {j_ax}, hlt⟩) = true := by')
        lines.append('  unfold table')
        if ax < B + S_bits:
            lines.append(f'  have hr_bit : (q.val % {S}).testBit {j_ax} = false := by')
            lines.append(f'    rw [show {S} = 2 ^ {S_bits} from rfl, testBit_mod_pow (by decide), hq]')
            lines.append(f'  have hdiv_eq : (q.val + 2 ^ {j_ax}) / {S} = q.val / {S} :=')
            lines.append(f'    (add_two_pow_div_mod_lt (w := q.val) (B := {S_bits}) (i := {j_ax}) (by decide) hq).1')
            lines.append(f'  have hmod_eq : (q.val + 2 ^ {j_ax}) % {S} = 2 ^ {j_ax} + q.val % {S} :=')
            lines.append(f'    (add_two_pow_div_mod_lt (w := q.val) (B := {S_bits}) (i := {j_ax}) (by decide) hq).2')
            lines.append(f'  have hr_lt : 2 ^ {j_ax} + q.val % {S} < {S} := by')
            lines.append(f'    rw [← hmod_eq]; exact Nat.mod_lt _ (by decide)')
            lines.append(f'  have hfin_s : (⟨(q.val + 2 ^ {j_ax}) / {S}, by omega⟩ : Fin {num_shards}) = ⟨q.val / {S}, by omega⟩ := Fin.ext hdiv_eq')
            lines.append(f'  have hfin_r : (⟨(q.val + 2 ^ {j_ax}) % {S}, Nat.mod_lt _ (by decide)⟩ : Fin {S}) = ⟨2 ^ {j_ax} + q.val % {S}, hr_lt⟩ := Fin.ext hmod_eq')
            lines.append('  rw [hfin_s, hfin_r]')
            lines.append(f'  suffices ∀ (s : Fin {num_shards}) (r : Fin {S}) (hr : r.val.testBit {j_ax} = false) (hlt\' : 2 ^ {j_ax} + r.val < {S}),')
            lines.append(f'      passes {bits} {n_words} (k * alpha ⟨{ax}, by decide⟩) (shardBlock s r) (shardBlock s ⟨2 ^ {j_ax} + r.val, hlt\'⟩) = true from')
            lines.append(f'    this ⟨q.val / {S}, by omega⟩ ⟨q.val % {S}, Nat.mod_lt _ (by decide)⟩ hr_bit hr_lt')
            lines.append('  intro s r hr hlt\'')
            lines.append('  fin_cases s')
            for s in range(num_shards):
                lines.append(f'  · exact F7Cert.{ns}.B{s:02d}.intra_{ax} r hr hlt\'')
        else:
            s_bit = ax - B - S_bits
            s_step = 1 << s_bit
            lines.append(f'  have hs_bit : (q.val / {S}).testBit {s_bit} = false := by')
            lines.append(f'    rw [show {S} = 2 ^ {S_bits} from rfl, show {s_bit} = {j_ax} - {S_bits} from rfl, testBit_div_pow (by decide), hq]')
            lines.append(f'  have hdiv_eq : (q.val + 2 ^ {j_ax}) / {S} = q.val / {S} + {s_step} :=')
            lines.append(f'    (add_two_pow_div_mod_ge (w := q.val) (B := {S_bits}) (i := {j_ax}) (by decide)).1')
            lines.append(f'  have hmod_eq : (q.val + 2 ^ {j_ax}) % {S} = q.val % {S} :=')
            lines.append(f'    (add_two_pow_div_mod_ge (w := q.val) (B := {S_bits}) (i := {j_ax}) (by decide)).2')
            lines.append(f'  have hs_lt : q.val / {S} + {s_step} < {num_shards} := by')
            lines.append(f'    rw [← hdiv_eq]; omega')
            lines.append(f'  have hfin_s : (⟨(q.val + 2 ^ {j_ax}) / {S}, by omega⟩ : Fin {num_shards}) = ⟨q.val / {S} + {s_step}, hs_lt⟩ := Fin.ext hdiv_eq')
            lines.append(f'  have hfin_r : (⟨(q.val + 2 ^ {j_ax}) % {S}, Nat.mod_lt _ (by decide)⟩ : Fin {S}) = ⟨q.val % {S}, Nat.mod_lt _ (by decide)⟩ := Fin.ext hmod_eq')
            lines.append('  rw [hfin_s, hfin_r]')
            lines.append(f'  suffices ∀ (s : Fin {num_shards}) (r : Fin {S}) (hs : s.val.testBit {s_bit} = false) (hlt\' : s.val + {s_step} < {num_shards}),')
            lines.append(f'      passes {bits} {n_words} (k * alpha ⟨{ax}, by decide⟩) (shardBlock s r) (shardBlock ⟨s.val + {s_step}, hlt\'⟩ r) = true from')
            lines.append(f'    this ⟨q.val / {S}, by omega⟩ ⟨q.val % {S}, Nat.mod_lt _ (by decide)⟩ hs_bit hs_lt')
            lines.append('  intro s r hs hlt\'')
            lines.append('  fin_cases s')
            for s in range(num_shards):
                if ((s >> s_bit) & 1) == 0:
                    cname = cross_lookup[(ax, s)]
                    lines.append(f'  · exact F7Cert.{ns}.{cname}.cross_pair_{s} r')
                else:
                    lines.append('  · exact absurd hs (by decide)')
        lines.append('')

    lines += [
        f'theorem table_crossing (q : Fin {num_blocks}) (i : Fin 20) (hi : {B} ≤ i.val)',
        f'    (hq : q.val.testBit (i.val - {B}) = false)',
        f'    (hlt : q.val + 2 ^ (i.val - {B}) < {num_blocks}) :',
        f'    passes {bits} {n_words} (k * alpha i) (table q) (table ⟨q.val + 2 ^ (i.val - {B}), hlt⟩) = true := by',
        '  fin_cases i',
    ]
    for ax in range(20):
        if ax < B:
            lines.append('  · exact absurd hi (by decide)')
        else:
            lines.append(f'  · exact table_crossing_{ax} q hq hlt')

    # Precompute concrete wordNat values for the 8 pins
    pin_words = [f7.word(party) for party in f7.PARTIES]
    lines += [
        '',
        'theorem pin_wordNat (c : Fin 8) :',
        '    wordNat (pin L c) = match c.val with',
    ]
    for c_idx, w in enumerate(pin_words):
        lines.append(f'      | {c_idx} => {w}')
    lines += [
        '      | _ => 0 := by',
        '  fin_cases c <;> decide',
        '',
        'theorem table_pins (c : Fin 8) (j : Fin 24) :',
        f'    decode {bits} (table ⟨wordNat (pin L c) / 2 ^ {B}, by have := wordNat_lt (pin L c); omega⟩)',
        f'      (wordNat (pin L c) % 2 ^ {B}) j = if pin R c j then k * beta j else 0 := by',
        '  fin_cases c',
    ]
    for c_idx, w in enumerate(pin_words):
        q_c = w // n_words
        slot_c = w % n_words
        lines += [
            f'  · have hq : (⟨wordNat (pin L ⟨{c_idx}, by decide⟩) / 2 ^ {B}, by have := wordNat_lt (pin L ⟨{c_idx}, by decide⟩); omega⟩ : Fin {num_blocks}) = ⟨{q_c}, by decide⟩ :=',
            '      Fin.ext (by dsimp only; rw [pin_wordNat]; decide)',
            f'    have hs : wordNat (pin L ⟨{c_idx}, by decide⟩) % 2 ^ {B} = {slot_c} := by',
            '      rw [pin_wordNat]; decide',
            '    change decode _ (table ⟨wordNat (pin L ⟨' + str(c_idx) + f', by decide⟩) / 2 ^ {B}, _⟩) (wordNat (pin L ⟨' + str(c_idx) + f', by decide⟩) % 2 ^ {B}) j = _',
            '    rw [hq, hs]',
            '    fin_cases j <;> rfl',
        ]
    lines += [
        '',
        f'/-- The full-cube F7 contraction map at scale {height}. -/',
        'def cert : Cert L R alpha beta Full k :=',
        f'  cubeCert {bits} {B} (by decide) table k',
        f'    (fun i => by fin_cases i <;> decide)',
        f'    (fun j => by fin_cases j <;> decide)',
        '    table_bounds',
        '    table_pins',
        '    table_internal',
        '    table_crossing',
        '',
        'theorem feasible : Nonempty (Cert L R alpha beta Full k) := ⟨cert⟩',
        '',
        f'end F7Cert.{ns}',
    ]
    (em_dir / f'{ns}.lean').write_text('\n'.join(lines) + '\n')
    total_mods = len(shard_names) + len(cross_names) + 1
    print(f'Done emitting {ns}: {total_mods} modules in {time.time() - t0:.1f} s', flush=True)


def main() -> None:
    shutil.rmtree(PROOFS / "F7Cert", ignore_errors=True)  # generated files only, also from older versions
    for name in sys.argv[1:] or maps.INDEX:
        values, info = maps.load(name)
        emit_full(values, f"Scale{info['scale']}", info["scale"], bits=info["bits"],
                  B=info["B"], S_bits=info["S_bits"], out_proofs=PROOFS)


if __name__ == "__main__":
    main()
