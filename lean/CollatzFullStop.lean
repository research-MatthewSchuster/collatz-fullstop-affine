-- Copyright (c) 2026 Matthew Schuster (research@MatthewSchuster.com)
-- SPDX-License-Identifier: MIT
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic

/-!
# CollatzFullStop.lean
Machine-checked verification of the Full-Stopping-Time Affine Constant `c(z)`:
1. Terminal Diophantine boundary equation `3^j * z + c = 2^k` (Definition 1.1).
2. Even scaling `c(2^m * z) = 2^m * c(z)` and mod-6 restriction `c % 6 ∈ {1, 5}` (Proposition 2.1).
3. The 1-cycle extension operator `(j, k, c) ↦ (j + 1, k + 2, 3*c + 2^k)` (Proposition 2.2).
4. Binary shift `c(2z + 1) = 2*c(z) - 3^j` & attractor recurrence `4*c - 3^j` (Theorem 2.3).
5. Intra-level Euler-totient invariance & cross-level `3z` coalescence (Theorem 4.1).
-/

namespace CollatzFullStop

/-- Single unaccelerated Collatz step C(n). -/
def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- s-fold iterate C^s(n). -/
def collatzIter : Nat → Nat → Nat
  | 0, n => n
  | s + 1, n => collatzIter s (collatzStep n)

/-- Step-accumulated affine state `(j, k, c)` along `s` steps from `n`. -/
def affineState : Nat → Nat → Nat × Nat × Nat
  | 0, _ => (0, 0, 0)
  | s + 1, n =>
    let (j, k, c) := affineState s n
    let curr := collatzIter s n
    if curr % 2 = 0 then
      (j, k + 1, c)
    else
      (j + 1, k, 3 * c + 2 ^ k)

/-- Helper: C^(s + 1)(n) = C(C^s(n)). -/
theorem collatzIter_succ_right (s n : Nat) :
    collatzIter (s + 1) n = collatzStep (collatzIter s n) := by
  induction s generalizing n with
  | zero => rfl
  | succ s ih =>
    simp only [collatzIter]
    exact ih (collatzStep n)

/-- Foundational Affine Identity (Eq. 2):
    For every `s` and `z`, `3^j * z + c = 2^k * C^s(z)`. -/
theorem affine_step_invariant (s z : Nat) :
    let (j, k, c) := affineState s z
    3 ^ j * z + c = 2 ^ k * collatzIter s z := by
  induction s with
  | zero =>
    simp [affineState, collatzIter]
  | succ s ih =>
    simp only [affineState, collatzIter_succ_right]
    rcases hst : affineState s z with ⟨j, k, c⟩
    rw [hst] at ih
    dsimp only at ih ⊢
    by_cases heven : collatzIter s z % 2 = 0
    · simp only [heven, ↓reduceIte, collatzStep]
      have hdiv : collatzIter s z = 2 * (collatzIter s z / 2) := by omega
      calc 3 ^ j * z + c
        _ = 2 ^ k * collatzIter s z := ih
        _ = 2 ^ k * (2 * (collatzIter s z / 2)) := by rw [← hdiv]
        _ = (2 ^ k * 2) * (collatzIter s z / 2) := by rw [Nat.mul_assoc]
        _ = 2 ^ (k + 1) * (collatzIter s z / 2) := by rw [← Nat.pow_succ]
    · simp only [heven, ↓reduceIte, collatzStep]
      calc 3 ^ (j + 1) * z + (3 * c + 2 ^ k)
        _ = 3 * (3 ^ j * z + c) + 2 ^ k := by rw [Nat.pow_succ]; ring
        _ = 3 * (2 ^ k * collatzIter s z) + 2 ^ k := by rw [ih]
        _ = 2 ^ k * (3 * collatzIter s z + 1) := by ring

/-- Definition 1.1 (Boundary Equation):
    Whenever `C^s(z) = 1`, `3^j * z + c = 2^k`. -/
theorem boundary_eq {s z : Nat} (h1 : collatzIter s z = 1) :
    let (j, k, c) := affineState s z
    3 ^ j * z + c = 2 ^ k := by
  have h := affine_step_invariant s z
  rcases hst : affineState s z with ⟨j, k, c⟩
  rw [hst] at h
  dsimp only at h ⊢
  rw [h1, Nat.mul_one] at h
  exact h

/-- Proposition 2.1 (Part 2):
    If `3^j * z + c = 2^k` with `j ≥ 1`, then `c % 3 ≠ 0`; if `c` is also odd, `c % 6 ∈ {1, 5}`. -/
theorem mod_three_ne_zero {z j k c : Nat} (hj : 1 ≤ j) (hb : 3 ^ j * z + c = 2 ^ k) :
    c % 3 ≠ 0 := by
  intro h3
  have hdvd3 : 3 ∣ 3 ^ j := dvd_pow_self 3 (by omega)
  have hdvd_lhs : 3 ∣ 3 ^ j * z + c := Nat.dvd_add (dvd_mul_of_dvd_left hdvd3 z) (Nat.dvd_of_mod_eq_zero h3)
  rw [hb] at hdvd_lhs
  have hprime : Nat.Prime 3 := by decide
  have h3dvd2 : 3 ∣ 2 := hprime.dvd_of_dvd_pow hdvd_lhs
  omega

theorem mod_six_in_one_five {z j k c : Nat} (hj : 1 ≤ j) (hodd : c % 2 = 1)
    (hb : 3 ^ j * z + c = 2 ^ k) :
    c % 6 = 1 ∨ c % 6 = 5 := by
  have h3 : c % 3 ≠ 0 := mod_three_ne_zero hj hb
  omega

/-- Proposition 2.2 (1-Cycle Extension Operator):
    `(j, k, c) ↦ (j + 1, k + 2, 3*c + 2^k)` preserves `3^j * z + c = 2^k`. -/
theorem one_cycle_ext {z j k c : Nat} (hb : 3 ^ j * z + c = 2 ^ k) :
    3 ^ (j + 1) * z + (3 * c + 2 ^ k) = 2 ^ (k + 2) := by
  calc 3 ^ (j + 1) * z + (3 * c + 2 ^ k)
    _ = 3 * (3 ^ j * z + c) + 2 ^ k := by rw [Nat.pow_succ]; ring
    _ = 3 * 2 ^ k + 2 ^ k := by rw [hb]
    _ = 2 ^ k * 4 := by ring
    _ = 2 ^ (k + 2) := by rw [Nat.pow_add]

/-- Theorem 2.3 (Part 1 — Binary Shift `z ↦ 2z + 1`):
    When `2z + 1` reaches 1 in `(j, k + 1)` steps with constant `c₂`, `c₂ + 3^j = 2 * c₁`. -/
theorem bin_shift_c {z j k c1 c2 : Nat}
    (hb1 : 3 ^ j * z + c1 = 2 ^ k)
    (hb2 : 3 ^ j * (2 * z + 1) + c2 = 2 ^ (k + 1)) :
    c2 + 3 ^ j = 2 * c1 := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
  rw [hpow, ← hb1] at hb2
  have hdist : 3 ^ j * (2 * z + 1) = 2 * (3 ^ j * z) + 3 ^ j := by ring
  omega

/-- Theorem 2.3 (Part 2 — Attractor Fiber Recurrence `4*A + 1`):
    When `4*A + 1` reaches 1 in `(j, k + 2)` steps with constant `c₂`, `c₂ + 3^j = 4 * c₁`. -/
theorem attractor_fiber_rec {A j k c1 c2 : Nat}
    (hb1 : 3 ^ j * A + c1 = 2 ^ k)
    (hb2 : 3 ^ j * (4 * A + 1) + c2 = 2 ^ (k + 2)) :
    c2 + 3 ^ j = 4 * c1 := by
  have hpow : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_add]; ring
  rw [hpow, ← hb1] at hb2
  have hdist : 3 ^ j * (4 * A + 1) = 4 * (3 ^ j * A) + 3 ^ j := by ring
  omega

/-- Theorem 4.1 (Part 1 — Intra-Level Euler-Totient Invariance):
    `z' = 2^φ(3^j) * z + ((2^φ(3^j) - 1) / 3^j) * c` satisfies `3^j * z' + c = 2^(k + φ(3^j))`. -/
theorem euler_totient_inv {z j k c : Nat} (hb : 3 ^ j * z + c = 2 ^ k) :
    let phi := Nat.totient (3 ^ j)
    let z' := 2 ^ phi * z + ((2 ^ phi - 1) / 3 ^ j) * c
    3 ^ j * z' + c = 2 ^ (k + phi) := by
  intro phi z'
  have hcop : Nat.Coprime 2 (3 ^ j) := Nat.Coprime.pow_right j (by decide)
  have htot : 2 ^ phi ≡ 1 [MOD 3 ^ j] := Nat.ModEq.pow_totient hcop
  have hdvd : 3 ^ j ∣ 2 ^ phi - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).mp htot.symm
  have hmul_div : 3 ^ j * ((2 ^ phi - 1) / 3 ^ j) = 2 ^ phi - 1 := Nat.mul_div_cancel' hdvd
  have hpos : 1 ≤ 2 ^ phi := Nat.one_le_two_pow
  have hsub : (2 ^ phi - 1) * c + c = 2 ^ phi * c := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left c hpos)]
  calc 3 ^ j * z' + c
    _ = 2 ^ phi * (3 ^ j * z) + (3 ^ j * ((2 ^ phi - 1) / 3 ^ j)) * c + c := by dsimp [z']; ring
    _ = 2 ^ phi * (3 ^ j * z) + ((2 ^ phi - 1) * c + c) := by rw [hmul_div]; ring
    _ = 2 ^ phi * (3 ^ j * z + c) := by rw [hsub]; ring
    _ = 2 ^ phi * 2 ^ k := by rw [hb]
    _ = 2 ^ (k + phi) := by rw [Nat.pow_add]; ring

/-- Theorem 4.1 (Part 2 — Cross-Level `3z` Coalescence):
    `3^j * z + c = 2^k` immediately rewrites as `3^(j - 1) * (3 * z) + c = 2^k` for `j ≥ 1`. -/
theorem three_z_coalesce {z j k c : Nat} (hj : 1 ≤ j) (hb : 3 ^ j * z + c = 2 ^ k) :
    3 ^ (j - 1) * (3 * z) + c = 2 ^ k := by
  have hexp : 3 ^ j = 3 ^ (j - 1) * 3 := by
    conv_lhs => rw [← Nat.sub_add_cancel hj, Nat.pow_succ]
  rw [hexp, Nat.mul_assoc] at hb
  exact hb

/-- Proposition 2.1 (Part 1a — Single Halving Step on `(j, k, c)`):
    `affineState (s + 1) (2 * z)` has `(j, k + 1, 2 * c)` where `(j, k, c) = affineState s z`. -/
theorem affineState_double (s z : Nat) :
    let (j, k, c) := affineState s z
    affineState (s + 1) (2 * z) = (j, k + 1, 2 * c) := by
  induction s with
  | zero =>
    have heven : (2 * z) % 2 = 0 := by omega
    simp [affineState, collatzIter, heven]
  | succ s ih =>
    rcases hst : affineState s z with ⟨j, k, c⟩
    rw [hst] at ih
    dsimp only at ih ⊢
    have hiter : collatzIter (s + 1) (2 * z) = collatzIter s z := by
      simp only [collatzIter, collatzStep]
      have heven : (2 * z) % 2 = 0 := by omega
      simp [heven]
    conv_lhs => unfold affineState
    rw [ih, hiter]
    dsimp only
    conv_rhs => unfold affineState
    rw [hst]
    dsimp only
    by_cases hmod : collatzIter s z % 2 = 0
    · simp [hmod]
    · simp only [hmod, ↓reduceIte]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      rw [Nat.pow_succ]; ring

/-- Proposition 2.1 (Part 1b — `2^m` Scaling Law `c(2^m * z) = 2^m * c(z)`):
    Prepending `m` doublings to `z` scales the affine constant `c` by `2^m`. -/
theorem affineState_pow2_scale (m s z : Nat) :
    let (j, k, c) := affineState s z
    affineState (s + m) (2 ^ m * z) = (j, k + m, 2 ^ m * c) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rcases hst : affineState s z with ⟨j, k, c⟩
    rw [hst] at ih
    dsimp only at ih ⊢
    have hpow : 2 ^ (m + 1) * z = 2 * (2 ^ m * z) := by rw [Nat.pow_succ]; ring
    have hstep : s + (m + 1) = (s + m) + 1 := by omega
    rw [hstep, hpow]
    have hd := affineState_double (s + m) (2 ^ m * z)
    rw [ih] at hd
    dsimp only at hd
    rw [hd]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    rw [Nat.pow_succ]; ring

/-- Proposition 4.2 (Case `m = 3` — Prefix Collapse `(1, 1, 3) ↦ (4, 1)`):
    For `z = 32 * r + 23` (`z ≡ 23 mod 32`), `z` reaches `w = 54 * r + 40` in 7 steps
    (2 odd + 5 even) and `3 * z` reaches the exact same `w = 54 * r + 40` in 6 steps (1 odd + 5 even). -/
theorem prefix_collapse_m3_core (r : Nat) :
    collatzIter 7 (32 * r + 23) = collatzIter 6 (3 * (32 * r + 23)) := by
  have step1_z : collatzStep (32 * r + 23) = 96 * r + 70 := by
    unfold collatzStep; have h : (32 * r + 23) % 2 ≠ 0 := by omega
    simp [h]; ring
  have step2_z : collatzStep (96 * r + 70) = 48 * r + 35 := by
    unfold collatzStep; have h : (96 * r + 70) % 2 = 0 := by omega
    simp [h]; omega
  have step3_z : collatzStep (48 * r + 35) = 144 * r + 106 := by
    unfold collatzStep; have h : (48 * r + 35) % 2 ≠ 0 := by omega
    simp [h]; ring
  have step4_z : collatzStep (144 * r + 106) = 72 * r + 53 := by
    unfold collatzStep; have h : (144 * r + 106) % 2 = 0 := by omega
    simp [h]; omega
  have step5_z : collatzStep (72 * r + 53) = 216 * r + 160 := by
    unfold collatzStep; have h : (72 * r + 53) % 2 ≠ 0 := by omega
    simp [h]; ring
  have step6_z : collatzStep (216 * r + 160) = 108 * r + 80 := by
    unfold collatzStep; have h : (216 * r + 160) % 2 = 0 := by omega
    simp [h]; omega
  have step7_z : collatzStep (108 * r + 80) = 54 * r + 40 := by
    unfold collatzStep; have h : (108 * r + 80) % 2 = 0 := by omega
    simp [h]; omega
  have step1_3z : collatzStep (3 * (32 * r + 23)) = 288 * r + 208 := by
    unfold collatzStep; have h : (3 * (32 * r + 23)) % 2 ≠ 0 := by omega
    simp [h]; ring
  have step2_3z : collatzStep (288 * r + 208) = 144 * r + 104 := by
    unfold collatzStep; have h : (288 * r + 208) % 2 = 0 := by omega
    simp [h]; omega
  have step3_3z : collatzStep (144 * r + 104) = 72 * r + 52 := by
    unfold collatzStep; have h : (144 * r + 104) % 2 = 0 := by omega
    simp [h]; omega
  have step4_3z : collatzStep (72 * r + 52) = 36 * r + 26 := by
    unfold collatzStep; have h : (72 * r + 52) % 2 = 0 := by omega
    simp [h]; omega
  have step5_3z : collatzStep (36 * r + 26) = 18 * r + 13 := by
    unfold collatzStep; have h : (36 * r + 26) % 2 = 0 := by omega
    simp [h]; omega
  have step6_3z : collatzStep (18 * r + 13) = 54 * r + 40 := by
    unfold collatzStep; have h : (18 * r + 13) % 2 ≠ 0 := by omega
    simp [h]; ring
  simp only [collatzIter, step1_z, step2_z, step3_z, step4_z, step5_z, step6_z, step7_z,
             step1_3z, step2_3z, step3_3z, step4_3z, step5_3z, step6_3z]

/-- Theorem 3.3 (Bounded Mixed-Radix Spectrum & Constructive Forbidden-`c` Predicate):
    Generates all reachable mixed-radix sums at level `j` bounded by `bound`. -/
def mixedRadixLevel : Nat → Nat → Nat → Nat → List Nat
  | 0, _, partialSum, bound => if partialSum ≤ bound then [partialSum] else []
  | rem + 1, prevA, partialSum, bound =>
    let weight := 3 ^ rem
    let maxA := Nat.log2 bound
    (List.range (maxA + 1)).flatMap fun a =>
      if prevA < a then
        let term := weight * 2 ^ a
        if partialSum + term ≤ bound then
          mixedRadixLevel rem a (partialSum + term) bound
        else []
      else []

/-- Constructive boolean check whether `n` is reachable in the mixed-radix `(3,2)` spectrum. -/
def isReachableC (n : Nat) : Bool :=
  if n = 0 then false
  else
    let maxJ := Nat.log2 n + 1
    (List.range (maxJ + 1)).any fun j =>
      if j = 0 then false
      else (mixedRadixLevel (j - 1) 0 (3 ^ (j - 1)) n).contains n

/-- Constructive boolean check whether `n ∈ {1, 5} (mod 6)` is a Forbidden `c` constant. -/
def isForbiddenC (n : Nat) : Bool :=
  (n % 6 = 1 ∨ n % 6 = 5) && !(isReachableC n)

/-- Machine-checked Forbidden `c` certificates (Theorem 3.3(2)): `{13, 17, 25} ⊂ ℱ`. -/
theorem forbidden_13 : isForbiddenC 13 = true := by decide
theorem forbidden_17 : isForbiddenC 17 = true := by decide
theorem forbidden_25 : isForbiddenC 25 = true := by decide
theorem reachable_37 : isReachableC 37 = true := by decide

/-- Theorem 4.3 (Case 1a — Intra-Level Divisibility Condition):
    Whenever `j₁ = j₂ = j` and `k₁ ≤ k₂` share `c`, `3^j` divides `2^(k₂ - k₁) - 1`. -/
theorem intra_level_dvd_two_pow_sub_one {z1 z2 j k1 k2 c : Nat}
    (hk : k1 ≤ k2)
    (hb1 : 3 ^ j * z1 + c = 2 ^ k1)
    (hb2 : 3 ^ j * z2 + c = 2 ^ k2) :
    3 ^ j ∣ 2 ^ (k2 - k1) - 1 := by
  have hdiff : 2 ^ k2 - 2 ^ k1 = 3 ^ j * (z2 - z1) := by
    rw [← hb2, ← hb1, Nat.mul_sub]
    omega
  have hpow_split : 2 ^ k2 = 2 ^ k1 * 2 ^ (k2 - k1) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hk]
  have hfac : 2 ^ k1 * (2 ^ (k2 - k1) - 1) = 3 ^ j * (z2 - z1) := by
    rw [Nat.mul_sub, Nat.mul_one, ← hpow_split]
    exact hdiff
  have hdvd : 3 ^ j ∣ 2 ^ k1 * (2 ^ (k2 - k1) - 1) := ⟨z2 - z1, hfac⟩
  have hcop : Nat.Coprime (3 ^ j) (2 ^ k1) :=
    Nat.Coprime.pow j k1 (by decide)
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- Theorem 4.3 (Case 1b — Multi-Step Euler-Totient Fiber Shift):
    For any `m ≥ 0`, shifting by `m * φ(3^j)` preserves `(j, c)` identically. -/
theorem euler_totient_iter {z j k c : Nat} (m : Nat) (hb : 3 ^ j * z + c = 2 ^ k) :
    let phi := Nat.totient (3 ^ j)
    let zm := 2 ^ (m * phi) * z + ((2 ^ (m * phi) - 1) / 3 ^ j) * c
    3 ^ j * zm + c = 2 ^ (k + m * phi) := by
  intro phi zm
  have hcop : Nat.Coprime 2 (3 ^ j) := Nat.Coprime.pow_right j (by decide)
  have htot1 : 2 ^ phi ≡ 1 [MOD 3 ^ j] := Nat.ModEq.pow_totient hcop
  have htotm : (2 ^ phi) ^ m ≡ 1 ^ m [MOD 3 ^ j] := Nat.ModEq.pow m htot1
  rw [← Nat.pow_mul, Nat.mul_comm phi m, Nat.one_pow] at htotm
  have hdvd : 3 ^ j ∣ 2 ^ (m * phi) - 1 := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp htotm.symm
  have hmul_div : 3 ^ j * ((2 ^ (m * phi) - 1) / 3 ^ j) = 2 ^ (m * phi) - 1 := Nat.mul_div_cancel' hdvd
  have hpos : 1 ≤ 2 ^ (m * phi) := Nat.one_le_two_pow
  have hsub : (2 ^ (m * phi) - 1) * c + c = 2 ^ (m * phi) * c := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left c hpos)]
  calc 3 ^ j * zm + c
    _ = 2 ^ (m * phi) * (3 ^ j * z) + (3 ^ j * ((2 ^ (m * phi) - 1) / 3 ^ j)) * c + c := by dsimp [zm]; ring
    _ = 2 ^ (m * phi) * (3 ^ j * z) + ((2 ^ (m * phi) - 1) * c + c) := by rw [hmul_div]; ring
    _ = 2 ^ (m * phi) * (3 ^ j * z + c) := by rw [hsub]; ring
    _ = 2 ^ (m * phi) * 2 ^ k := by rw [hb]
    _ = 2 ^ (k + m * phi) := by rw [Nat.pow_add]; ring

/-- Theorem 4.3 (Case 2 — Equal-Halving Cross-Level Necessity `z₂ = 3^(j₁ - j₂) * z₁`):
    Whenever `j₁ > j₂ > 1` share `(k, c)`, `z₂` is algebraically forced to equal `3^(j₁ - j₂) * z₁`. -/
theorem equal_halving_implies_three_pow {z1 z2 j1 j2 k c : Nat}
    (hj : j2 ≤ j1)
    (hb1 : 3 ^ j1 * z1 + c = 2 ^ k)
    (hb2 : 3 ^ j2 * z2 + c = 2 ^ k) :
    z2 = 3 ^ (j1 - j2) * z1 := by
  have heq : 3 ^ j2 * z2 = 3 ^ j1 * z1 := by omega
  have hsplit : 3 ^ j1 = 3 ^ j2 * 3 ^ (j1 - j2) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hj]
  rw [hsplit, Nat.mul_assoc] at heq
  have hpos : 0 < 3 ^ j2 := Nat.pos_of_ne_zero (by positivity)
  exact Nat.eq_of_mul_eq_mul_left hpos heq

/-- Proposition 4.2 (Case `m = 4` — Prefix Collapse `(1, 1, 1, 3) ↦ (3, 2, 1)`):
    For `z = 64 * r + 15` (`z ≡ 15 mod 64`), `z` reaches `w = 162 * r + 40` in 9 unaccelerated steps
    (3 odd + 6 even) and `3 * z` reaches the exact same `w = 162 * r + 40` in 8 steps (2 odd + 6 even). -/
theorem prefix_collapse_m4_core (r : Nat) :
    collatzIter 9 (64 * r + 15) = collatzIter 8 (3 * (64 * r + 15)) := by
  have s1 : collatzStep (64 * r + 15) = 192 * r + 46 := by
    unfold collatzStep; have h : (64 * r + 15) % 2 ≠ 0 := by omega
    simp [h]; ring
  have s2 : collatzStep (192 * r + 46) = 96 * r + 23 := by
    unfold collatzStep; have h : (192 * r + 46) % 2 = 0 := by omega
    simp [h]; omega
  have s3 : collatzStep (96 * r + 23) = 288 * r + 70 := by
    unfold collatzStep; have h : (96 * r + 23) % 2 ≠ 0 := by omega
    simp [h]; ring
  have s4 : collatzStep (288 * r + 70) = 144 * r + 35 := by
    unfold collatzStep; have h : (288 * r + 70) % 2 = 0 := by omega
    simp [h]; omega
  have s5 : collatzStep (144 * r + 35) = 432 * r + 106 := by
    unfold collatzStep; have h : (144 * r + 35) % 2 ≠ 0 := by omega
    simp [h]; ring
  have s6 : collatzStep (432 * r + 106) = 216 * r + 53 := by
    unfold collatzStep; have h : (432 * r + 106) % 2 = 0 := by omega
    simp [h]; omega
  have s7 : collatzStep (216 * r + 53) = 648 * r + 160 := by
    unfold collatzStep; have h : (216 * r + 53) % 2 ≠ 0 := by omega
    simp [h]; ring
  have s8 : collatzStep (648 * r + 160) = 324 * r + 80 := by
    unfold collatzStep; have h : (648 * r + 160) % 2 = 0 := by omega
    simp [h]; omega
  have s9 : collatzStep (324 * r + 80) = 162 * r + 40 := by
    unfold collatzStep; have h : (324 * r + 80) % 2 = 0 := by omega
    simp [h]; omega
  have t1 : collatzStep (3 * (64 * r + 15)) = 576 * r + 136 := by
    unfold collatzStep; have h : (3 * (64 * r + 15)) % 2 ≠ 0 := by omega
    simp [h]; ring
  have t2 : collatzStep (576 * r + 136) = 288 * r + 68 := by
    unfold collatzStep; have h : (576 * r + 136) % 2 = 0 := by omega
    simp [h]; omega
  have t3 : collatzStep (288 * r + 68) = 144 * r + 34 := by
    unfold collatzStep; have h : (288 * r + 68) % 2 = 0 := by omega
    simp [h]; omega
  have t4 : collatzStep (144 * r + 34) = 72 * r + 17 := by
    unfold collatzStep; have h : (144 * r + 34) % 2 = 0 := by omega
    simp [h]; omega
  have t5 : collatzStep (72 * r + 17) = 216 * r + 52 := by
    unfold collatzStep; have h : (72 * r + 17) % 2 ≠ 0 := by omega
    simp [h]; ring
  have t6 : collatzStep (216 * r + 52) = 108 * r + 26 := by
    unfold collatzStep; have h : (216 * r + 52) % 2 = 0 := by omega
    simp [h]; omega
  have t7 : collatzStep (108 * r + 26) = 54 * r + 13 := by
    unfold collatzStep; have h : (108 * r + 26) % 2 = 0 := by omega
    simp [h]; omega
  have t8 : collatzStep (54 * r + 13) = 162 * r + 40 := by
    unfold collatzStep; have h : (54 * r + 13) % 2 ≠ 0 := by omega
    simp [h]; ring
  simp only [collatzIter, s1, s2, s3, s4, s5, s6, s7, s8, s9,
             t1, t2, t3, t4, t5, t6, t7, t8]

end CollatzFullStop

