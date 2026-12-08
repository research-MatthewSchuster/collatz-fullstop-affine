#!/usr/bin/env python3
# -*- coding: utf-8 -*-
# Copyright (c) 2026 Matthew Schuster (research@MatthewSchuster.com)
# SPDX-License-Identifier: MIT
"""
Filename: collatz_c06_collision_completeness.py
Project:  Collatz Full Stopping Time Affine Constant (c) Study
Purpose:  Attack Path A — Test whether 100% of c > 1 collision classes up to
          LIMIT are generated from a unique minimal root z_min solely via:
            (1) 3z coalescence steps (z -> 3z, preserving c and k)
            (2) Euler-totient fiber shifts (z -> 2^phi(3^j)*z + ((2^phi(3^j)-1)/3^j)*c)
          Flags any 'exotic' collision not reachable from z_min.
"""
from collections import defaultdict, deque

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

def euler_shift(z: int, j: int, c: int) -> int:
    """Compute next intra-level c-invariant neighbor using phi(3^j) = 2 * 3^(j-1)."""
    phi = 2 * (3 ** (j - 1))
    pow2 = 1 << phi
    three_j = 3 ** j
    return pow2 * z + ((pow2 - 1) // three_j) * c

if __name__ == "__main__":
    LIMIT = 1_000_000
    c_groups = defaultdict(list)

    for z in range(3, LIMIT + 1, 2):
        j, k, c, slides = collatz_full_invariants(z)
        c_groups[ c ].append((z, j, k, slides))

    multi_classes = {c: entries for c, entries in c_groups.items() if len(entries) > 1}
    exotic_classes = []

    for c, entries in multi_classes.items():
        # Entries are naturally sorted by z ascending
        observed_z = {item[ 0 ] for item in entries}
        z_min, j_min, k_min, _ = entries[ 0 ]

        # BFS forward from z_min using ONLY (1) z -> 3z and (2) euler_shift(z, j, c)
        reachable = set()
        queue = deque([ (z_min, j_min) ])
        reachable.add(z_min)

        while queue:
            curr_z, curr_j = queue.popleft()

            # Operator 1: 3z coalescence step (only valid if curr_j > 1)
            if curr_j > 1:
                next_3z = 3 * curr_z
                if next_3z <= LIMIT and next_3z not in reachable:
                    reachable.add(next_3z)
                    queue.append((next_3z, curr_j - 1))

            # Operator 2: Euler-totient fiber shift (avoid huge pow2 if phi is large)
            if curr_j <= 12:
                next_eu = euler_shift(curr_z, curr_j, c)
                if next_eu <= LIMIT and next_eu not in reachable:
                    reachable.add(next_eu)
                    queue.append((next_eu, curr_j))

        unexplained = observed_z - reachable
        if unexplained:
            exotic_classes.append((c, entries, unexplained))

    print(f"Scanned odd z in [3..{LIMIT}]:")
    print(f"  Distinct c > 1 values:          {len(c_groups)}")
    print(f"  Collision classes (count > 1):  {len(multi_classes)}")
    print(f"  Exotic / unexplained classes:   {len(exotic_classes)}")

    if exotic_classes:
        print("\nEXOTIC COLLISIONS FOUND:")
        for c, entries, unexp in exotic_classes[ :10 ]:
            print(f"  c = {c} | unexplained z = {sorted(unexp)}")
            for item in entries:
                print("    ", item)
    else:
        print("\nRESULT: 100.0% of all c > 1 collision classes are completely generated")
        print("        from a unique minimal root z_min via 3z & Euler-totient operators!")
