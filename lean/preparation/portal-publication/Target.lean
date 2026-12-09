import Mathlib

open scoped BigOperators

/-- The integer in `[1,n]` represented by a `Fin n` value. -/
def GaiserZavhorodkoRado_pointValue (n : ℕ) (x : Fin n) : ℕ := x.1 + 1

/-- A solution of `L_k`, with variables allowed to repeat. -/
def GaiserZavhorodkoRado_lEquation (k n : ℕ) (xs : Fin (k + 1) → Fin n) : Prop :=
  (∑ i : Fin k,
      GaiserZavhorodkoRado_pointValue n (xs ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) =
    GaiserZavhorodkoRado_pointValue n (xs ⟨k, Nat.lt_succ_self k⟩)

/-- A solution of `U_ell`, with variables allowed to repeat. -/
def GaiserZavhorodkoRado_uEquation (ell n : ℕ) (xs : Fin (ell + 1) → Fin n) : Prop :=
  (∑ i : Fin ell,
      (1 : ℚ) /
        (GaiserZavhorodkoRado_pointValue n
          (xs ⟨i.1, Nat.lt_succ_of_lt i.2⟩) : ℚ)) =
    (1 : ℚ) /
      (GaiserZavhorodkoRado_pointValue n (xs ⟨ell, Nat.lt_succ_self ell⟩) : ℚ)

/-- A red monochromatic `L_k` solution in a two-coloring of `[1,n]`. -/
def GaiserZavhorodkoRado_redLkSolution
    (k n : ℕ) (color : Fin n → Bool) : Prop :=
  ∃ xs : Fin (k + 1) → Fin n,
    GaiserZavhorodkoRado_lEquation k n xs ∧ ∀ i, color (xs i) = true

/-- A blue monochromatic `U_ell` solution in a two-coloring of `[1,n]`. -/
def GaiserZavhorodkoRado_blueUellSolution
    (ell n : ℕ) (color : Fin n → Bool) : Prop :=
  ∃ xs : Fin (ell + 1) → Fin n,
    GaiserZavhorodkoRado_uEquation ell n xs ∧ ∀ i, color (xs i) = false

/-- Every red-blue coloring of `[1,n]` has a red `L_k` or blue `U_ell` solution. -/
def GaiserZavhorodkoRado_offDiagonalRadoProperty
    (k ell n : ℕ) : Prop :=
  ∀ color : Fin n → Bool,
    GaiserZavhorodkoRado_redLkSolution k n color ∨
      GaiserZavhorodkoRado_blueUellSolution ell n color

/-- The least positive `n` with the off-diagonal Rado property, when it exists. -/
noncomputable def GaiserZavhorodkoRado_offDiagonalRadoNumber
    (k ell : ℕ) : ℕ := by
  classical
  by_cases h : ∃ n : ℕ, 0 < n ∧
      GaiserZavhorodkoRado_offDiagonalRadoProperty k ell n
  · exact Nat.find h
  · exact 0

/-- Gaiser--Zavhorodko, Open Problem 5.1 with the requested fixed-`k` scope. -/
def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    ∃ ell₀ : ℕ, 2 ≤ ell₀ ∧ ∀ ell : ℕ, ell₀ ≤ ell →
      GaiserZavhorodkoRado_offDiagonalRadoNumber k ell ≤ (k + 1) * ell
