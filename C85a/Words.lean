module

public import C85a.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Iterated Cuntz words

The killed-walk proof iterates the two-by-two block isomorphism.  This file
constructs the corresponding Cuntz word operators and proves their exact
orthogonality relation (equation (4.2) of the paper).
-/

noncomputable section

namespace Optim.Commutators.IsCuntzPair

variable {A : Type*} [Ring A] [StarRing A] {u v : A}

/-- A binary word of length `m`. -/
abbrev BinaryWord (m : ℕ) := Fin m → Fin 2

/-- Hamming weight of a binary word. -/
def wordWeight {m : ℕ} (α : BinaryWord m) : ℕ :=
  ∑ i, (α i : ℕ)

@[simp]
theorem wordWeight_zero (α : BinaryWord 0) : wordWeight α = 0 := by
  simp [wordWeight]

@[simp]
theorem wordWeight_succ {m : ℕ} (α : BinaryWord (m + 1)) :
    wordWeight α = (α 0 : ℕ) + wordWeight (Fin.tail α) := by
  simp [wordWeight, Fin.sum_univ_succ, Fin.tail]

/-- The ordered product `s_{α₁}⋯s_{αₘ}` associated to a binary word. -/
def wordOperator (u v : A) : {m : ℕ} → BinaryWord m → A
  | 0, _ => 1
  | _ + 1, α => letter u v (α 0) * wordOperator u v (Fin.tail α)

@[simp]
theorem wordOperator_zero (α : BinaryWord 0) : wordOperator u v α = 1 := rfl

@[simp]
theorem wordOperator_succ {m : ℕ} (α : BinaryWord (m + 1)) :
    wordOperator u v α = letter u v (α 0) * wordOperator u v (Fin.tail α) := rfl

/-- The two Cuntz letters are orthonormal. -/
theorem star_letter_mul_letter (h : IsCuntzPair u v) (i j : Fin 2) :
    star (letter u v i) * letter u v j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [h.star_mul_u, h.star_mul_v, h.star_u_mul_v, h.star_v_mul_u]

private theorem star_letter_mul_word_mul_letter_mul_word
    (h : IsCuntzPair u v) (i j : Fin 2) (x y : A) :
    star (letter u v i * x) * (letter u v j * y) =
      if i = j then star x * y else 0 := by
  calc
    star (letter u v i * x) * (letter u v j * y) =
        star x * (star (letter u v i) * letter u v j) * y := by
          rw [star_mul]
          noncomm_ring
    _ = _ := by rw [star_letter_mul_letter h]; split_ifs <;> simp

/-- Distinct Cuntz words have orthogonal ranges, while each word is an
isometry.  This is the first identity in equation (4.2). -/
theorem star_wordOperator_mul_wordOperator (h : IsCuntzPair u v) :
    ∀ {m : ℕ} (α β : BinaryWord m),
      star (wordOperator u v α) * wordOperator u v β =
        if α = β then 1 else 0 := by
  intro m
  induction m with
  | zero =>
      intro α β
      have hab : α = β := Subsingleton.elim _ _
      simp [hab]
  | succ m ih =>
      intro α β
      by_cases hhead : α 0 = β 0
      · by_cases hab : α = β
        · subst β
          simp only [wordOperator_succ]
          rw [star_letter_mul_word_mul_letter_mul_word h]
          simp [ih]
        · have htail : Fin.tail α ≠ Fin.tail β := by
            intro ht
            apply hab
            calc
              α = Fin.cons (α 0) (Fin.tail α) := (Fin.cons_self_tail α).symm
              _ = Fin.cons (β 0) (Fin.tail β) := by rw [hhead, ht]
              _ = β := Fin.cons_self_tail β
          simp only [wordOperator_succ]
          rw [star_letter_mul_word_mul_letter_mul_word h]
          simp [hhead, hab, ih, htail]
      · have hab : α ≠ β := fun hab ↦ hhead (congrFun hab 0)
        simp only [wordOperator_succ]
        rw [star_letter_mul_word_mul_letter_mul_word h]
        simp [hhead, hab]

/-- The range projections of all words of a fixed length sum to one.  This is
the second identity in equation (4.2). -/
theorem sum_wordOperator_mul_star_wordOperator (h : IsCuntzPair u v) :
    ∀ m : ℕ, ∑ α : BinaryWord m,
      wordOperator u v α * star (wordOperator u v α) = 1 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
      calc
        (∑ α : BinaryWord (m + 1),
            wordOperator u v α * star (wordOperator u v α)) =
            ∑ p : Fin 2 × BinaryWord m,
              wordOperator u v (Fin.cons p.1 p.2) *
                star (wordOperator u v (Fin.cons p.1 p.2)) := by
                  symm
                  exact (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Fin 2)).sum_comp
                    (fun α : BinaryWord (m + 1) ↦
                      wordOperator u v α * star (wordOperator u v α))
        _ = ∑ a : Fin 2, letter u v a *
              (∑ α : BinaryWord m,
                wordOperator u v α * star (wordOperator u v α)) *
              star (letter u v a) := by
                rw [Fintype.sum_prod_type]
                apply Finset.sum_congr rfl
                intro a _
                rw [Finset.mul_sum, Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro α _
                simp only [wordOperator_succ, Fin.cons_zero, Fin.tail_cons, star_mul]
                noncomm_ring
        _ = ∑ a : Fin 2, letter u v a * star (letter u v a) := by rw [ih]; simp
        _ = 1 := by
          rw [Fin.sum_univ_two]
          simpa [letter, add_comm] using h.range_sum

/-- Block coordinates after `m` iterations of the Cuntz isomorphism. -/
def iteratedBlock (m : ℕ) (u v z : A) : Matrix (BinaryWord m) (BinaryWord m) A :=
  fun α β ↦ star (wordOperator u v α) * z * wordOperator u v β

@[simp]
theorem iteratedBlock_apply (m : ℕ) (z : A) (α β : BinaryWord m) :
    iteratedBlock m u v z α β =
      star (wordOperator u v α) * z * wordOperator u v β := rfl

/-- The iterated block coordinates reconstruct the original element. -/
theorem iteratedBlock_reconstruction (h : IsCuntzPair u v) (m : ℕ) (z : A) :
    (∑ α : BinaryWord m, ∑ β : BinaryWord m,
      wordOperator u v α * iteratedBlock m u v z α β *
        star (wordOperator u v β)) = z := by
  calc
    _ = (∑ α : BinaryWord m,
          wordOperator u v α * star (wordOperator u v α)) * z *
        (∑ β : BinaryWord m,
          wordOperator u v β * star (wordOperator u v β)) := by
      symm
      simp_rw [Finset.sum_mul, Finset.mul_sum, iteratedBlock]
      apply Finset.sum_congr rfl
      intro α _
      apply Finset.sum_congr rfl
      intro β _
      noncomm_ring
    _ = z := by rw [sum_wordOperator_mul_star_wordOperator h m]; simp

theorem iteratedBlock_injective (h : IsCuntzPair u v) (m : ℕ) :
    Function.Injective (iteratedBlock m u v) := by
  intro x y hxy
  rw [← iteratedBlock_reconstruction h m x, ← iteratedBlock_reconstruction h m y]
  simp only [hxy]

end Optim.Commutators.IsCuntzPair
