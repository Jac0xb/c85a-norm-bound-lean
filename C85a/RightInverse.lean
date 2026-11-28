module

public import C85a.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# The algebraic right-inverse identity

This file formalizes the identity `T L = I - E` from Section 3.  Coordinates
of `Yₙ` are represented by `Fin (n - 1)`; `extended x r` uses the paper's
one-based coordinate `r` and is zero at the two boundary sites.
-/

noncomputable section

namespace Optim.Commutators

open IsCuntzPair

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- A vector in the paper's space `Yₙ = B(H)^{n-1}`. -/
abbrev YVector (n : ℕ) (A : Type*) := Fin (n - 1) → A

/-- A vector in the paper's space `Xₙ = B(H)^n`. -/
abbrev XVector (n : ℕ) (A : Type*) := Fin n → A

/-- Extend a `Yₙ` vector by zero at paper coordinates `1` and `n+1`. -/
def extended (n : ℕ) (x : YVector n A) (r : ℕ) : A :=
  if h : 2 ≤ r ∧ r ≤ n then x ⟨r - 2, by omega⟩ else 0

@[simp]
theorem extended_apply (n : ℕ) (x : YVector n A) (r : ℕ)
    (h₁ : 2 ≤ r) (h₂ : r ≤ n) :
    extended n x r = x ⟨r - 2, by omega⟩ := by
  simp [extended, h₁, h₂]

@[simp]
theorem extended_below (n : ℕ) (x : YVector n A) (r : ℕ) (h : r < 2) :
    extended n x r = 0 := by
  simp [extended, (not_le_of_gt h)]

@[simp]
theorem extended_above (n : ℕ) (x : YVector n A) (r : ℕ) (h : n < r) :
    extended n x r = 0 := by
  simp [extended, (not_le_of_gt h)]

@[simp]
theorem extended_fin (n : ℕ) (x : YVector n A) (k : Fin (n - 1)) :
    extended n x (k + 2) = x k := by
  rw [extended_apply]
  · congr
  · omega
  · omega

/-- The commutator operator `T` from equation (3.2). -/
def commutatorMap (n : ℕ) (u v : A) (b : XVector n A) : YVector n A :=
  fun k ↦
    commutator v (b ⟨k + 1, by omega⟩) +
      commutator u (b ⟨k, by omega⟩)

/-- The elementary lift `L` from equation (3.3). -/
def elementaryLift (n : ℕ) (u v : A) (x : YVector n A) : XVector n A :=
  fun i ↦
    -(1 / 2 : ℂ) • (extended n x (i + 1) * star v) -
      (1 / 2 : ℂ) • (extended n x (i + 2) * star u)

/-- The block-walk operator `E` from equation (3.4). -/
def walkOperator (n : ℕ) (u v : A) (x : YVector n A) : YVector n A :=
  fun k ↦
    (1 / 2 : ℂ) •
      (v * extended n x (k + 2) * star v +
        v * extended n x (k + 3) * star u +
        u * extended n x (k + 1) * star v +
        u * extended n x (k + 2) * star u)

/-- The scalar tridiagonal block appearing in equation (3.6). -/
def localWalkBlock (n : ℕ) (x : YVector n A) (k : Fin (n - 1)) :
    Matrix (Fin 2) (Fin 2) A
  | 0, 0 => (1 / 2 : ℂ) • extended n x (k + 2)
  | 0, 1 => (1 / 2 : ℂ) • extended n x (k + 3)
  | 1, 0 => (1 / 2 : ℂ) • extended n x (k + 1)
  | 1, 1 => (1 / 2 : ℂ) • extended n x (k + 2)

/-- Equation (3.6): Cuntz block coordinates turn `E` into a scalar
tridiagonal block. -/
theorem block_walkOperator (n : ℕ) (u v : A) (h : IsCuntzPair u v)
    (x : YVector n A) (k : Fin (n - 1)) :
    block u v (walkOperator n u v x k) = localWalkBlock n x k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, walkOperator, localWalkBlock, mul_add, add_mul, mul_assoc,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h.star_mul_u, h.star_mul_v,
      h.star_u_mul_v, h.star_v_mul_u] <;>
    simp [← mul_assoc, h.star_mul_u, h.star_mul_v, h.star_u_mul_v, h.star_v_mul_u]

/-- Lemma 3.1: the elementary lift is an inverse up to the walk operator. -/
theorem commutatorMap_elementaryLift (n : ℕ) (u v : A) (h : IsCuntzPair u v)
    (x : YVector n A) :
    commutatorMap n u v (elementaryLift n u v x) = x - walkOperator n u v x := by
  funext k
  simp only [commutatorMap, elementaryLift, walkOperator, commutator, Pi.sub_apply]
  rw [extended_fin n x k]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  simp only [mul_sub, sub_mul, mul_neg, neg_mul, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, h.star_mul_u, h.star_mul_v, h.star_u_mul_v,
    h.star_v_mul_u, mul_one, mul_zero, sub_zero, zero_sub, neg_neg, mul_assoc]
  module

end Optim.Commutators
