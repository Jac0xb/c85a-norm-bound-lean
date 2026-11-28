module

public import C85a.RightInverse
public import C85a.Words
public import Mathlib.Tactic

@[expose] public section

/-!
# Iterated block path formula

This is a recursive, boundary-safe form of Lemma 4.2.  The value
`pathEntry n x r α β` follows the difference walk determined by `(α,β)`;
it becomes zero immediately when the current site leaves `{2,…,n}`.
-/

noncomputable section

namespace Optim.Commutators

open Function IsCuntzPair

open scoped Classical

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- One step of the difference walk, with row letter first and column letter
second. -/
def shiftCoordinate (r : ℕ) : Fin 2 → Fin 2 → ℕ
  | 0, 0 => r
  | 0, 1 => r + 1
  | 1, 0 => r - 1
  | 1, 1 => r

theorem shiftCoordinate_int_sub (r : ℕ) (a b : Fin 2) (hr : 1 ≤ r) :
    (shiftCoordinate r a b : ℤ) - (r : ℤ) = (b : ℤ) - (a : ℤ) := by
  fin_cases a <;> fin_cases b <;> simp [shiftCoordinate] <;> omega

/-- Recursive coefficient of a killed binary difference path. -/
def pathEntry (n : ℕ) (x : YVector n A) :
    {m : ℕ} → ℕ → BinaryWord m → BinaryWord m → A
  | 0, r, _, _ => extended n x r
  | _ + 1, r, α, β =>
      if 2 ≤ r ∧ r ≤ n then
        (1 / 2 : ℂ) • pathEntry n x (shiftCoordinate r (α 0) (β 0))
          (Fin.tail α) (Fin.tail β)
      else 0

/-- The scalar point source `η⁽ʲ⁾`. -/
def scalarPointSource (n j : ℕ) : YVector n A :=
  fun k ↦ if (k : ℕ) + 2 = j then 1 else 0

theorem extended_scalarPointSource (n j r : ℕ) :
    extended n (scalarPointSource (A := A) n j) r =
      if 2 ≤ r ∧ r ≤ n ∧ r = j then 1 else 0 := by
  by_cases hr : 2 ≤ r ∧ r ≤ n
  · rw [extended_apply n _ r hr.1 hr.2]
    have hcoord : ((⟨r - 2, by omega⟩ : Fin (n - 1)) : ℕ) + 2 = r := by
      simp only [Fin.isValue]
      omega
    simp [scalarPointSource, hcoord, hr]
  · rw [extended]
    have hfalse : ¬(2 ≤ r ∧ r ≤ n ∧ r = j) := by
      intro h
      exact hr ⟨h.1, h.2.1⟩
    simp [hr, hfalse]

/-- Predicate saying that the difference path stays in `{2,…,n}` and ends
at the source site `j`. -/
def pathReaches (n j : ℕ) :
    {m : ℕ} → ℕ → BinaryWord m → BinaryWord m → Prop
  | 0, r, _, _ => 2 ≤ r ∧ r ≤ n ∧ r = j
  | _ + 1, r, α, β =>
      2 ≤ r ∧ r ≤ n ∧
        pathReaches n j (shiftCoordinate r (α 0) (β 0)) (Fin.tail α) (Fin.tail β)

/-- A surviving path can only connect words whose Hamming-weight difference
equals its net spatial displacement. -/
theorem pathReaches_wordWeight (n j : ℕ) :
    ∀ {m : ℕ} (α β : BinaryWord m) (r : ℕ),
      pathReaches n j r α β →
        (j : ℤ) - (r : ℤ) = (wordWeight β : ℤ) - (wordWeight α : ℤ) := by
  intro m
  induction m with
  | zero =>
      intro α β r h
      simp only [pathReaches] at h
      simp [h.2.2]
  | succ m ih =>
      intro α β r h
      simp only [pathReaches] at h
      have htail := ih (Fin.tail α) (Fin.tail β)
        (shiftCoordinate r (α 0) (β 0)) h.2.2
      have hshift := shiftCoordinate_int_sub r (α 0) (β 0) (by omega)
      simp only [wordWeight_succ, Nat.cast_add]
      omega

/-- For a scalar point source, every iterated block coefficient is scalar:
it is `2⁻ᵐ` exactly on the surviving paths and zero otherwise. -/
theorem pathEntry_scalarPointSource (n j : ℕ) :
    ∀ {m : ℕ} (α β : BinaryWord m) (r : ℕ),
      pathEntry n (scalarPointSource (A := A) n j) r α β =
        if pathReaches n j r α β then ((1 / 2 : ℂ) ^ m) • (1 : A) else 0 := by
  classical
  intro m
  induction m with
  | zero =>
      intro α β r
      simp [pathEntry, pathReaches, extended_scalarPointSource]
  | succ m ih =>
      intro α β r
      by_cases hr : 2 ≤ r ∧ r ≤ n
      · rw [pathEntry]
        simp only [hr, ↓reduceIte, pathReaches]
        rw [ih]
        by_cases hp : pathReaches n j (shiftCoordinate r (α 0) (β 0))
            (Fin.tail α) (Fin.tail β)
        · simp [hp, hr, pow_succ, smul_smul, mul_comm]
        · simp [hp, hr]
      · rw [pathEntry]
        have hfalse : ¬pathReaches n j r α β := by
          intro hp
          exact hr ⟨hp.1, hp.2.1⟩
        simp [hr, hfalse]

private theorem wordBlock_succ {m : ℕ} {u v z : A} (a b : Fin 2)
    (α β : BinaryWord m) :
    star (wordOperator u v (Fin.cons a α)) * z * wordOperator u v (Fin.cons b β) =
      star (wordOperator u v α) * block u v z a b * wordOperator u v β := by
  simp only [wordOperator_succ, Fin.cons_zero, Fin.tail_cons, star_mul, block]
  noncomm_ring

/-- Recursive path formula.  Taking `r=i` in paper coordinates and unfolding
`pathEntry` gives the product-of-indicators formula in Lemma 4.2. -/
theorem iterated_walk_path (n : ℕ) (u v : A) (h : IsCuntzPair u v)
    (x : YVector n A) :
    ∀ {m : ℕ} (α β : BinaryWord m) (r : ℕ),
      star (wordOperator u v α) *
          extended n ((walkOperator n u v)^[m] x) r *
          wordOperator u v β =
        pathEntry n x r α β := by
  intro m
  induction m with
  | zero =>
      intro α β r
      have hab : α = β := Subsingleton.elim _ _
      subst β
      simp [pathEntry]
  | succ m ih =>
      intro α β r
      by_cases hr : 2 ≤ r ∧ r ≤ n
      · let k : Fin (n - 1) := ⟨r - 2, by omega⟩
        have hk : (k : ℕ) + 2 = r := by
          dsimp [k]
          omega
        have hk1 : (k : ℕ) + 1 = r - 1 := by omega
        have hk3 : (k : ℕ) + 3 = r + 1 := by omega
        rw [Function.iterate_succ_apply']
        rw [extended_apply n _ r hr.1 hr.2]
        change star (wordOperator u v α) *
            walkOperator n u v ((walkOperator n u v)^[m] x) k *
            wordOperator u v β = pathEntry n x r α β
        rw [show α = Fin.cons (α 0) (Fin.tail α) from (Fin.cons_self_tail α).symm]
        rw [show β = Fin.cons (β 0) (Fin.tail β) from (Fin.cons_self_tail β).symm]
        rw [wordBlock_succ]
        have hblock := block_walkOperator n u v h
          ((walkOperator n u v)^[m] x) k
        rw [congrFun (congrFun hblock (α 0)) (β 0)]
        generalize ha : α 0 = a
        generalize hb : β 0 = b
        fin_cases a <;> fin_cases b <;>
          simp only [localWalkBlock, shiftCoordinate, pathEntry, hr, ↓reduceIte,
            Fin.cons_zero, Fin.tail_cons, true_and, if_true, Algebra.mul_smul_comm,
            Algebra.smul_mul_assoc] <;>
          rw [← ih (Fin.tail α) (Fin.tail β)] <;>
          simp only [hk, hk1, hk3]
      · have her : extended n ((walkOperator n u v)^[Nat.succ m] x) r = 0 := by
          rw [extended]
          simp [hr]
        change star (wordOperator u v α) *
            extended n ((walkOperator n u v)^[Nat.succ m] x) r *
            wordOperator u v β = pathEntry n x r α β
        rw [her]
        simp [pathEntry, hr]

/-- Scalar specialization of the path formula, corresponding to equations
(4.4)--(4.5). -/
theorem iterated_walk_scalarPointSource (n j : ℕ) (u v : A)
    (h : IsCuntzPair u v) {m : ℕ} (α β : BinaryWord m) (r : ℕ) :
    star (wordOperator u v α) *
          extended n ((walkOperator n u v)^[m] (scalarPointSource n j)) r *
          wordOperator u v β =
      if pathReaches n j r α β then ((1 / 2 : ℂ) ^ m) • (1 : A) else 0 := by
  rw [iterated_walk_path n u v h, pathEntry_scalarPointSource]


section UpperAndReverseBarriers

/-- Reverses the bit order of a binary word of length `m`. -/
def revWord {m : ℕ} (α : BinaryWord m) : BinaryWord m :=
  fun i => α i.rev

/-- Word reversal as an involution on `BinaryWord m`. -/
def revWordEquiv (m : ℕ) : BinaryWord m ≃ BinaryWord m where
  toFun := revWord
  invFun := revWord
  left_inv α := by funext i; simp [revWord]
  right_inv α := by funext i; simp [revWord]

theorem wordWeight_revWord {m : ℕ} (α : BinaryWord m) :
    wordWeight (revWord α) = wordWeight α := by
  let e : Fin m ≃ Fin m := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  simpa [wordWeight, revWord] using
    Fintype.sum_equiv e (fun i => (α i.rev : ℕ)) (fun i => (α i : ℕ)) (fun _ => rfl)

theorem wordWeight_le {m : ℕ} (α : BinaryWord m) : wordWeight α ≤ m := by
  calc
    wordWeight α = ∑ i : Fin m, (α i : ℕ) := rfl
    _ ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (α i).isLt
    _ = m := by simp

/-- Net prefix displacement `∑_{i < k} (β_i - α_i)` after the first `k` steps. -/
def prefixDiff {m : ℕ} (α β : BinaryWord m) (k : ℕ) : ℤ :=
  ∑ i : Fin m, if (i : ℕ) < k then (β i : ℤ) - (α i : ℤ) else 0

@[simp]
theorem prefixDiff_zero {m : ℕ} (α β : BinaryWord m) : prefixDiff α β 0 = 0 := by
  simp [prefixDiff]

theorem prefixDiff_succ {m : ℕ} (α β : BinaryWord (m + 1)) (k : ℕ) :
    prefixDiff α β (k + 1) =
      ((β 0 : ℤ) - (α 0 : ℤ)) + prefixDiff (Fin.tail α) (Fin.tail β) k := by
  simp [prefixDiff, Fin.sum_univ_succ, Fin.tail]

/-- Inductive upper-barrier condition: every prefix displacement is at most `d`. -/
def prefixBound (d : ℤ) : {m : ℕ} → BinaryWord m → BinaryWord m → Prop
  | 0, _, _ => 0 ≤ d
  | _ + 1, α, β =>
      0 ≤ d ∧ prefixBound (d - ((β 0 : ℤ) - (α 0 : ℤ))) (Fin.tail α) (Fin.tail β)

theorem prefixBound_iff_forall_prefix :
    ∀ {m : ℕ} (d : ℤ) (α β : BinaryWord m),
      prefixBound d α β ↔ ∀ k : ℕ, k ≤ m → prefixDiff α β k ≤ d
  | 0, d, α, β => by
      simp [prefixBound, prefixDiff]
  | m + 1, d, α, β => by
      rw [prefixBound, prefixBound_iff_forall_prefix]
      constructor
      · intro ⟨hd, htail⟩ k hk
        cases k with
        | zero => simpa [prefixDiff_zero] using hd
        | succ k' =>
            rw [prefixDiff_succ]
            have h := htail k' (by omega)
            omega
      · intro h
        refine ⟨by simpa [prefixDiff_zero] using h 0 (Nat.zero_le _), ?_⟩
        intro k' hk'
        have h1 := h (k' + 1) (by omega)
        rw [prefixDiff_succ] at h1
        omega

theorem prefixDiff_revWord {m : ℕ} (α β : BinaryWord m) (k : ℕ) (hk : k ≤ m) :
    prefixDiff (revWord β) (revWord α) k =
      ((wordWeight α : ℤ) - (wordWeight β : ℤ)) + prefixDiff α β (m - k) := by
  let e : Fin m ≃ Fin m := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  have hsum :
      prefixDiff (revWord β) (revWord α) k =
        ∑ i : Fin m, if (i.rev : ℕ) < k then (α i : ℤ) - (β i : ℤ) else 0 := by
    unfold prefixDiff revWord
    exact Fintype.sum_equiv e
      (fun i => if (i : ℕ) < k then (α i.rev : ℤ) - (β i.rev : ℤ) else 0)
      (fun i => if (i.rev : ℕ) < k then (α i : ℤ) - (β i : ℤ) else 0)
      (fun i => by simp [e])
  rw [hsum]
  have hpt :
      ∀ i : Fin m,
        (if (i.rev : ℕ) < k then (α i : ℤ) - (β i : ℤ) else 0) =
          ((α i : ℤ) - (β i : ℤ)) +
            (if (i : ℕ) < m - k then (β i : ℤ) - (α i : ℤ) else 0) := by
    intro i
    have hi : (i.rev : ℕ) = m - ((i : ℕ) + 1) := Fin.val_rev i
    have him : (i : ℕ) < m := i.isLt
    by_cases h1 : (i : ℕ) < m - k
    · have h2 : ¬ ((i.rev : ℕ) < k) := by omega
      simp only [h1, h2, ↓reduceIte]
      ring
    · have h2 : (i.rev : ℕ) < k := by omega
      simp only [h1, h2, ↓reduceIte]
      ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [wordWeight, Nat.cast_sum]
  rfl

/-- Upper-barrier killed pair predicate `B_{m, d}(α, β)` with net shift `d`. -/
def upperKilled (d : ℤ) {m : ℕ} (α β : BinaryWord m) : Prop :=
  (wordWeight β : ℤ) - (wordWeight α : ℤ) = d ∧ prefixBound d α β

theorem prefixBound_of_pathReaches {n j : ℕ} :
    ∀ {m : ℕ} {α β : BinaryWord m} {r : ℕ},
      pathReaches n j r α β → prefixBound ((n : ℤ) - (r : ℤ)) α β
  | 0, _, _, r, h => by
      simp only [pathReaches] at h
      simp only [prefixBound]
      omega
  | _ + 1, α, β, r, h => by
      simp only [pathReaches] at h
      simp only [prefixBound]
      refine ⟨by omega, ?_⟩
      have hshift := shiftCoordinate_int_sub r (α 0) (β 0) (by omega)
      have hsub := prefixBound_of_pathReaches h.2.2
      have heq : (n : ℤ) - (r : ℤ) - ((β 0 : ℤ) - (α 0 : ℤ)) =
          (n : ℤ) - (shiftCoordinate r (α 0) (β 0) : ℤ) := by omega
      rwa [heq]

theorem pathReaches_end_bounds {n j : ℕ} :
    ∀ {m : ℕ} {α β : BinaryWord m} {r : ℕ},
      pathReaches n j r α β → 2 ≤ j ∧ j ≤ n
  | 0, _, _, _, h => by
      simp only [pathReaches] at h
      omega
  | _ + 1, _, _, _, h => pathReaches_end_bounds h.2.2

theorem upperKilled_of_pathReaches_top {n r m : ℕ} {α β : BinaryWord m}
    (h : pathReaches n n r α β) :
    r ≤ n ∧ upperKilled ((n : ℤ) - (r : ℤ)) α β := by
  have hrn : r ≤ n := by
    cases m with
    | zero => exact h.2.1
    | succ => exact h.2.1
  refine ⟨hrn, (pathReaches_wordWeight n n α β r h).symm, prefixBound_of_pathReaches h⟩

theorem upperKilled_revWord_of_pathReaches_right {n j m : ℕ} {α β : BinaryWord m}
    (h : pathReaches n j n α β) :
    j ≤ n ∧ upperKilled ((n : ℤ) - (j : ℤ)) (revWord β) (revWord α) := by
  have hjn : j ≤ n := (pathReaches_end_bounds h).2
  refine ⟨hjn, ?_⟩
  have hw := pathReaches_wordWeight n j α β n h
  have hp := (prefixBound_iff_forall_prefix ((n : ℤ) - (n : ℤ)) α β).1
    (prefixBound_of_pathReaches h)
  refine ⟨?_, ?_⟩
  · simp only [wordWeight_revWord]
    omega
  · rw [prefixBound_iff_forall_prefix]
    intro k hk
    rw [prefixDiff_revWord α β k hk]
    have hpref : prefixDiff α β (m - k) ≤ 0 := by
      simpa using hp (m - k) (Nat.sub_le m k)
    have hdiff : (wordWeight β : ℤ) - (wordWeight α : ℤ) = (j : ℤ) - (n : ℤ) := hw.symm
    omega

end UpperAndReverseBarriers

end Optim.Commutators
