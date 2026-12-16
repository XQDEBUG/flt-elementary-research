import Transport215
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Align finite extensions at the trivial modulus as well as finite places. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Align
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {S K A : Type} [Field K] [Field A] [Algebra K A] [FiniteDimensional K A]

theorem basis_one (K A : Type) [Field K] [Field A] [Algebra K A] [FiniteDimensional K A] :
    ∃ b : Module.Basis (Fin (Module.finrank K A)) K A, ∃ i, b i = 1 := by
  have h : LinearIndepOn K id ({1} : Set A) := (linearIndepOn_singleton_iff K).mpr one_ne_zero
  let b := Module.Basis.extend h
  let i : h.extend (Set.subset_univ _) := ⟨1,Module.Basis.subset_extend h (Set.mem_singleton _)⟩
  let e := b.indexEquiv (Module.finBasis K A)
  refine ⟨b.reindex e, e i, ?_⟩
  rw [Module.Basis.reindex_apply, e.symm_apply_apply]
  exact Module.Basis.extend_apply_self h i

theorem trivial_above {v : AbsoluteValue K ℝ} (hv : ¬ v.IsNontrivial)
    (p : AbsoluteValue A ℝ) (ep : ∀ a, p (algebraMap K A a) = v a) :
    ¬ p.IsNontrivial := by
  let b := Module.finBasis K A
  have bounded (x : A) : p x ≤ ∑ i, p (b i) := by
    calc
      p x = p (∑ i, b.repr x i • b i) := congrArg p (b.sum_repr x).symm
      _ ≤ ∑ i, p (b.repr x i • b i) := p.sum_le _ _
      _ ≤ ∑ i, p (b i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Algebra.smul_def, map_mul, ep]
        refine mul_le_of_le_one_left (p.nonneg _) ?_
        rcases eq_or_ne (b.repr x i) 0 with h|h
        · rw [h,map_zero]; exact zero_le_one
        exact (AbsoluteValue.not_isNontrivial_apply hv h).le
  intro hp
  obtain ⟨x,hx⟩ := hp.exists_abv_gt_one
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (∑ i, p (b i)) hx
  exact hn.not_ge ((map_pow p x n).symm.trans_le (bounded (x^n)))

theorem prescribed_all [IsGalois K A] {W : Finset S → ℝ}
    {v : AbsoluteValue K ℝ} (R : Price W v) {p q : AbsoluteValue A ℝ}
    (hp : IsNonarchimedean p) (ep : ∀ a, p (algebraMap K A a) = v a)
    (P : Price W q) (eq : ∀ a, q (algebraMap K A a) = v a)
    (old : ∀ {Z : Type} [Finite Z] (L : Layout S Z) (T : Z → K),
      P.val L (algebraMap K A ∘ T) = R.val L T) :
    ∃ Q : Price W p, ∀ {Z : Type} [Finite Z] (L : Layout S Z) (T : Z → K),
      Q.val L (algebraMap K A ∘ T) = R.val L T := by
  by_cases hv : v.IsNontrivial
  · exact prescribed R hv hp ep P eq old
  have e : p = q := by
    apply AbsoluteValue.ext
    intro x
    rcases eq_or_ne x 0 with h|h
    · rw [h,map_zero,map_zero]
    exact (AbsoluteValue.not_isNontrivial_apply (trivial_above hv p ep) h).trans
      (AbsoluteValue.not_isNontrivial_apply (trivial_above hv q eq) h).symm
  subst p
  exact ⟨P,old⟩

end FLT215.Align

#print axioms FLT215.Align.basis_one
#print axioms FLT215.Align.trivial_above
#print axioms FLT215.Align.prescribed_all
