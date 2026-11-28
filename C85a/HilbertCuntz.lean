module

public import C85a.MatrixCollapse
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.SetTheory.Cardinal.Arithmetic

@[expose] public section

/-!
# Cuntz isometries on an infinite-dimensional Hilbert space

We split a Hilbert basis into two equicardinal pieces and extend the two
reindexings isometrically.  This supplies the Cuntz pair required by the
operator-valued nonlinear construction.
-/

noncomputable section

namespace Optim.Commutators

open Cardinal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

private theorem hilbertBasis_index_infinite {ι : Type*} (b : HilbertBasis ι ℂ H)
    (hH : ¬ Module.Finite ℂ H) : Infinite ι := by
  rw [← not_finite_iff_infinite]
  intro hfin
  letI : Finite ι := hfin
  letI : Fintype ι := Fintype.ofFinite ι
  exact hH (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)

private theorem infinite_bool_prod_equiv (ι : Type*) [Infinite ι] :
    Nonempty (Bool × ι ≃ ι) := by
  rw [← Cardinal.eq]
  rw [Cardinal.mk_prod]
  have htwo : (2 : Cardinal) ≤ #ι :=
    (show (2 : Cardinal) < ℵ₀ from Cardinal.natCast_lt_aleph0).le.trans
      (Cardinal.aleph0_le_mk ι)
  have hmul := Cardinal.mul_eq_right (Cardinal.aleph0_le_mk ι) htwo
    (by norm_num : (2 : Cardinal) ≠ 0)
  simpa using hmul

/-- The isometric embedding whose range is one half of a partitioned Hilbert basis. -/
private def halfEmbedding {ι : Type*} (b : HilbertBasis ι ℂ H)
    (e : Bool × ι ≃ ι) (i : Bool) : H →ₗᵢ[ℂ] H :=
  let f : ι → ι := fun j ↦ e (i, j)
  let hf : Function.Injective f := fun _ _ h ↦ (Prod.mk.inj (e.injective h)).2
  ((b.orthonormal.comp f hf).orthogonalFamily.linearIsometry).comp
    b.repr.toLinearIsometry

private theorem halfEmbedding_apply_basis {ι : Type*} (b : HilbertBasis ι ℂ H)
    (e : Bool × ι ≃ ι) (i : Bool) (j : ι) :
    halfEmbedding b e i (b j) = b (e (i, j)) := by
  classical
  simp [halfEmbedding, HilbertBasis.repr_self,
    OrthogonalFamily.linearIsometry_apply_single,
    LinearIsometry.toSpanSingleton_apply]

private theorem adjoint_halfEmbedding_apply_basis {ι : Type*}
    (b : HilbertBasis ι ℂ H) (e : Bool × ι ≃ ι) (i k : Bool) (j : ι) :
    (halfEmbedding b e i).toContinuousLinearMap.adjoint (b (e (k, j))) =
      if i = k then b j else 0 := by
  classical
  by_cases hik : i = k
  · subst k
    simp only [↓reduceIte]
    apply b.repr.injective
    ext l
    rw [b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (halfEmbedding b e i (b l)) (b (e (i, j))) = _
    rw [halfEmbedding_apply_basis, (orthonormal_iff_ite.mp b.orthonormal)]
    simp only [e.injective.eq_iff, Prod.mk.injEq, true_and]
    change (if l = j then 1 else 0) = b.repr (b j) l
    rw [b.repr_self]
    simp [lp.single_apply, Pi.single_apply, eq_comm]
  · simp only [hik, ↓reduceIte]
    apply b.repr.injective
    ext l
    rw [b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (halfEmbedding b e i (b l)) (b (e (k, j))) = _
    rw [halfEmbedding_apply_basis, (orthonormal_iff_ite.mp b.orthonormal)]
    simp [e.injective.eq_iff, Prod.mk.injEq, hik]

private theorem halfEmbedding_star_mul {ι : Type*} (b : HilbertBasis ι ℂ H)
    (e : Bool × ι ≃ ι) (i : Bool) :
    star (halfEmbedding b e i).toContinuousLinearMap *
        (halfEmbedding b e i).toContinuousLinearMap = 1 := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact LinearIsometry.adjoint_comp_self (halfEmbedding b e i)

private theorem halfEmbedding_star_mul_other {ι : Type*} (b : HilbertBasis ι ℂ H)
    (e : Bool × ι ≃ ι) {i k : Bool} (hik : i ≠ k) :
    star (halfEmbedding b e i).toContinuousLinearMap *
        (halfEmbedding b e k).toContinuousLinearMap = 0 := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext_on
    (show Dense (Submodule.span ℂ (Set.range b) : Set H) by
      rw [dense_iff_closure_eq]
      rw [← Submodule.topologicalClosure_coe, b.dense_span]
      simp)
  rintro _ ⟨j, rfl⟩
  simp [ContinuousLinearMap.mul_apply, halfEmbedding_apply_basis,
    adjoint_halfEmbedding_apply_basis, hik]

private theorem halfEmbedding_range_sum {ι : Type*} (b : HilbertBasis ι ℂ H)
    (e : Bool × ι ≃ ι) :
    (halfEmbedding b e false).toContinuousLinearMap *
          star (halfEmbedding b e false).toContinuousLinearMap +
        (halfEmbedding b e true).toContinuousLinearMap *
          star (halfEmbedding b e true).toContinuousLinearMap = 1 := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext_on
    (show Dense (Submodule.span ℂ (Set.range b) : Set H) by
      rw [dense_iff_closure_eq]
      rw [← Submodule.topologicalClosure_coe, b.dense_span]
      simp)
  rintro _ ⟨a, rfl⟩
  obtain ⟨⟨k, j⟩, rfl⟩ := e.surjective a
  cases k <;>
    simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply,
      adjoint_halfEmbedding_apply_basis, halfEmbedding_apply_basis]

/-- Every infinite-dimensional complex Hilbert space supports a Cuntz pair. -/
theorem exists_cuntzPair_of_not_module_finite (hH : ¬ Module.Finite ℂ H) :
    ∃ u v : H →L[ℂ] H, IsCuntzPair u v := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  letI : Infinite ι := hilbertBasis_index_infinite b hH
  let e : Bool × ι ≃ ι := (infinite_bool_prod_equiv ι).some
  let v := (halfEmbedding b e false).toContinuousLinearMap
  let u := (halfEmbedding b e true).toContinuousLinearMap
  refine ⟨u, v, ?_⟩
  refine
    { star_mul_u := halfEmbedding_star_mul b e true
      star_mul_v := halfEmbedding_star_mul b e false
      star_u_mul_v := halfEmbedding_star_mul_other b e (by decide)
      star_v_mul_u := halfEmbedding_star_mul_other b e (by decide)
      range_sum := ?_ }
  simpa [u, v, add_comm] using halfEmbedding_range_sum b e

section FiniteFamilies

private theorem infinite_fin_prod_equiv (n : ℕ) (hn : 0 < n)
    (ι : Type*) [Infinite ι] : Nonempty (Fin n × ι ≃ ι) := by
  rw [← Cardinal.eq, Cardinal.mk_prod]
  have hncard : (n : Cardinal) ≤ #ι :=
    (show (n : Cardinal) < ℵ₀ from Cardinal.natCast_lt_aleph0).le.trans
    (Cardinal.aleph0_le_mk ι)
  have hmul := Cardinal.mul_eq_right (Cardinal.aleph0_le_mk ι) hncard
    (by simpa using hn.ne')
  simpa using hmul

private def basisEmbedding {ι : Type*} (b : HilbertBasis ι ℂ H)
    {n : ℕ} (e : Fin n × ι ≃ ι) (i : Fin n) : H →ₗᵢ[ℂ] H :=
  let f : ι → ι := fun j ↦ e (i, j)
  let hf : Function.Injective f := fun _ _ h ↦ (Prod.mk.inj (e.injective h)).2
  ((b.orthonormal.comp f hf).orthogonalFamily.linearIsometry).comp
    b.repr.toLinearIsometry

private theorem basisEmbedding_apply_basis {ι : Type*} (b : HilbertBasis ι ℂ H)
    {n : ℕ} (e : Fin n × ι ≃ ι) (i : Fin n) (j : ι) :
    basisEmbedding b e i (b j) = b (e (i, j)) := by
  classical
  simp [basisEmbedding, HilbertBasis.repr_self,
    OrthogonalFamily.linearIsometry_apply_single,
    LinearIsometry.toSpanSingleton_apply]

private theorem adjoint_basisEmbedding_apply_basis {ι : Type*}
    (b : HilbertBasis ι ℂ H) {n : ℕ} (e : Fin n × ι ≃ ι)
    (i k : Fin n) (j : ι) :
    (basisEmbedding b e i).toContinuousLinearMap.adjoint (b (e (k, j))) =
      if i = k then b j else 0 := by
  classical
  by_cases hik : i = k
  · subst k
    simp only [↓reduceIte]
    apply b.repr.injective
    ext l
    rw [b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (basisEmbedding b e i (b l)) (b (e (i, j))) = _
    rw [basisEmbedding_apply_basis, (orthonormal_iff_ite.mp b.orthonormal)]
    simp only [e.injective.eq_iff, Prod.mk.injEq, true_and]
    change (if l = j then 1 else 0) = b.repr (b j) l
    rw [b.repr_self]
    simp [lp.single_apply, Pi.single_apply, eq_comm]
  · simp only [hik, ↓reduceIte]
    apply b.repr.injective
    ext l
    rw [b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (basisEmbedding b e i (b l)) (b (e (k, j))) = _
    rw [basisEmbedding_apply_basis, (orthonormal_iff_ite.mp b.orthonormal)]
    simp [e.injective.eq_iff, Prod.mk.injEq, hik]

private theorem basisEmbedding_cuntzFamily {ι : Type*}
    (b : HilbertBasis ι ℂ H) {n : ℕ} (e : Fin n × ι ≃ ι) :
    IsCuntzFamily (fun i ↦ (basisEmbedding b e i).toContinuousLinearMap) := by
  classical
  constructor
  · intro i k
    by_cases hik : i = k
    · subst k
      simp only [↓reduceIte, ContinuousLinearMap.star_eq_adjoint]
      exact LinearIsometry.adjoint_comp_self (basisEmbedding b e i)
    · simp only [hik, ↓reduceIte, ContinuousLinearMap.star_eq_adjoint]
      apply ContinuousLinearMap.ext_on
        (show Dense (Submodule.span ℂ (Set.range b) : Set H) by
          rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, b.dense_span]
          simp)
      rintro _ ⟨j, rfl⟩
      simp [basisEmbedding_apply_basis, adjoint_basisEmbedding_apply_basis, hik]
  · simp_rw [ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext_on
      (show Dense (Submodule.span ℂ (Set.range b) : Set H) by
        rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, b.dense_span]
        simp)
    rintro _ ⟨a, rfl⟩
    obtain ⟨⟨k, j⟩, rfl⟩ := e.surjective a
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.mul_apply,
      adjoint_basisEmbedding_apply_basis]
    rw [Finset.sum_eq_single k]
    · simp [basisEmbedding_apply_basis]
    · intro i _ hik
      simp only [hik, ↓reduceIte]
      simp
    · simp

/-- An infinite-dimensional Hilbert space has a Cuntz family of every positive finite size. -/
theorem exists_cuntzFamily_fin (n : ℕ) (hn : 0 < n)
    (hH : ¬ Module.Finite ℂ H) :
    ∃ s : Fin n → (H →L[ℂ] H), IsCuntzFamily s := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  letI : Infinite ι := hilbertBasis_index_infinite b hH
  let e : Fin n × ι ≃ ι := (infinite_fin_prod_equiv n hn ι).some
  exact ⟨fun i ↦ (basisEmbedding b e i).toContinuousLinearMap,
    basisEmbedding_cuntzFamily b e⟩

end FiniteFamilies

end Optim.Commutators
