#!/usr/bin/env python3
# -*- coding: utf-8 -*-
# Copyright (c) 2026 Matthew Schuster (research@MatthewSchuster.com)
# SPDX-License-Identifier: MIT
"""
Filename: collatz_c08_deep_2adic_lift.py
Project:  Collatz Full Stopping Time Affine Constant (c) Study
Purpose:  Iteratively lift the 2-adic residue class of z0 = 251001 (mod 2^18)
          to push 3^r * z collision chains beyond Length 10 (L = 11, 12, 13+),
          and display the coalescence cascade across all L terms.
"""

def collatz_full_invariants(z: int):
    """Return (j, k, c, slides) for positive integer z."""
    curr = z
    j = k = c = 0
    slides = []
    while curr != 1:
        if curr % 2 == 0:
            curr //= 2
            k += 1
        else:
            c = 3 * c + (1 << k)
            curr = 3 * curr + 1
            j += 1
            s = (curr & -curr).bit_length() - 1
            slides.append(s)
            curr >>= s
            k += s
    return j, k, c, slides

def chain_length_from(z: int) -> int:
    """Measure exact length of the (k, c)-invariant 3^r * z chain starting at z."""
    j0, k0, c0, _ = collatz_full_invariants(z)
    length = 1
    curr_z = z
    while True:
        next_z = 3 * curr_z
        nj, nk, nc, _ = collatz_full_invariants(next_z)
        if nk == k0 and nc == c0 and nj == j0 - length:
            length += 1
            curr_z = next_z
        else:
            break
    return length

def find_pair_merge(z1: int, z2: int):
    """Find first odd node w where z1 and z2 share identical halving depth k_m."""
    def odd_map(n: int):
        curr = n
        j = k = 0
        m = {curr: (0, 0)}
        while curr != 1:
            curr = 3 * curr + 1
            j += 1
            s = (curr & -curr).bit_length() - 1
            curr >>= s
            k += s
            m[curr] = (j, k)
        return m

    m1 = odd_map(z1)
    m2 = odd_map(z2)
    hits = []
    for w in set(m1.keys()) & set(m2.keys()):
        j1, k1 = m1[w]
        j2, k2 = m2[w]
        if k1 == k2 and j1 == j2 + 1:
            hits.append((k1, w))
    hits.sort()
    return hits[ 0 ] if hits else (None, None)

def climb_2adic_chains(seed: int = 251001, start_bits: int = 18, q_per_level: int = 25000):
    """Iteratively lift 2-adic residue classes whenever a longer chain is discovered."""
    best_z = seed
    best_L = chain_length_from(seed)
    mod_bits = start_bits
    records = [ (best_L, best_z, mod_bits) ]

    print(f"Starting climb from z0 = {seed} (Length = {best_L}, mod 2^{mod_bits})...\n")

    while True:
        step = 1 << mod_bits
        r = best_z % step
        improved = False

        for q in range(1, q_per_level + 1):
            z = step * q + r
            L = chain_length_from(z)
            if L > best_L:
                # Ensure z is a true root (not preceded by z/3)
                if z % 3 == 0:
                    pj, pk, pc, _ = collatz_full_invariants(z // 3)
                    j0, k0, c0, _ = collatz_full_invariants(z)
                    if pk == k0 and pc == c0 and pj == j0 + 1:
                        continue

                best_L = L
                best_z = z
                # Lock in enough 2-adic bits to preserve the new prefix depth
                mod_bits = max(mod_bits + 2, z.bit_length())
                records.append((best_L, best_z, mod_bits))
                print(f"  [NEW RECORD] Length = {best_L:<3} | z0 = {best_z:<16} | lifting to mod 2^{mod_bits}")
                improved = True
                break

        if not improved:
            break

    return records

if __name__ == "__main__":
    records = climb_2adic_chains(seed=251001, start_bits=18, q_per_level=30000)
    top_L, top_z, _ = records[ -1 ]

    print("\n" + "=" * 90)
    print(f"MAXIMAL CHAIN FOUND: Length = {top_L} (root z0 = {top_z})")
    print("=" * 90)
    curr = top_z
    for idx in range(top_L):
        j, k, c, _ = collatz_full_invariants(curr)
        merge_info = ""
        if idx < top_L - 1:
            km, wm = find_pair_merge(curr, 3 * curr)
            merge_info = f"-> merges w/ 3^{idx+1}*z0 at w={wm} (k={km})"
        print(f"  3^{idx:<2} * z0 = {curr:<18} | j={j:<3} | k={k:<3} | {merge_info}")
        curr *= 3

    _, _, c_shared, _ = collatz_full_invariants(top_z)
    print(f"\nShared affine constant c ({len(str(c_shared))} digits):\n  {c_shared}")
