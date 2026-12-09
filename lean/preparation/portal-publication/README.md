# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    For each fixed k ≥ 3, is f(L_k, U_ℓ) ≤ (k+1)ℓ eventually? (Gaiser–Zavhorodko, Open Problem 5.1)

## Original statement

    Fix an integer k ≥ 3. Does there exist an integer ℓ₀ = ℓ₀(k) such that for every integer ℓ ≥ ℓ₀, the off-diagonal Rado number f(L_k, U_ℓ) satisfies f(L_k, U_ℓ) ≤ (k+1)ℓ? Here L_k is x₁ + ··· + x_k = x_{k+1}, U_ℓ is 1/x₁ + ··· + 1/x_ℓ = 1/x_{ℓ+1}, variables may repeat, and f(L_k,U_ℓ) is the least positive n such that every red-blue coloring of {1,…,n} has a red solution to L_k or a blue solution to U_ℓ.

## Source or original work

    Collier Gaiser and Mykyta Zavhorodko, Off-diagonal Rado numbers for equations with unit fractions, arXiv:2612.02949v1 (2026), Section 5, printed and PDF p. 16, Open Problem 5.1, text lines 981–982.

## Definitions and assumptions

    The threshold ℓ₀ may depend on the fixed k and is required to satisfy ℓ₀ ≥ 2, matching the source domain ℓ ≥ 2. The quantifier range is k ≥ 3 and all ℓ ≥ ℓ₀. The equations use positive integers and variables are not required to be distinct. The source proves existence of f(L_k,U_ℓ) for all k,ℓ ≥ 2 in Theorem 2.6.
