import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Algebra.Order.Ring.IsNonarchimedean

/-! Alignment of two extensions of a nontrivial finite-place modulus.
The only approximation step separates one absolute value from the other
members of two finite Galois orbits. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Align
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L]

def twist (p : AbsoluteValue L ℝ) (σ : L ≃ₐ[K] L) : AbsoluteValue L ℝ where
  toFun x := p (σ x)
  map_mul' x y := by rw [map_mul, map_mul]
  nonneg' x := p.nonneg _
  eq_zero' x := by simp
  add_le' x y := by rw [map_add]; exact p.add_le ..

theorem normalized {p q : AbsoluteValue L ℝ} (he : p.IsEquiv q) {a : L}
    (h : 1 < p a) (ha : p a = q a) : p = q := by
  obtain ⟨c,_,hc⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp he
  have hw : p a ^ c = p a ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact (congrFun hc a).trans ha.symm
  have ec := (Real.rpow_right_inj (zero_lt_one.trans h) h.ne').mp hw
  apply AbsoluteValue.ext
  intro x
  simpa only [ec,Real.rpow_one] using congrFun hc x

theorem separate (s : Finset (AbsoluteValue L ℝ)) (p : s) {a : L}
    (ha : 1 < p.val a) (hn : ∀ q : s, q.val a = p.val a) :
    ∃ x : L, 1 < p.val x ∧ ∀ q ∈ s, q ≠ p.val → q x < 1 := by
  have nontriv (q : s) : q.val.IsNontrivial := by
    have hq : 1 < q.val a := by rw [hn q]; exact ha
    refine ⟨a,?_,hq.ne'⟩
    intro he
    rw [he,map_zero] at hq
    exact (not_lt_of_ge zero_le_one) hq
  have diff : Pairwise fun i j : s => ¬i.val.IsEquiv j.val := by
    intro i j hij he
    exact hij (Subtype.ext (normalized he (a := a) (by rw [hn i]; exact ha)
      ((hn i).trans (hn j).symm)))
  obtain ⟨x,hx,hh⟩ := AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv
    (v := fun q : s => q.val) nontriv diff p
  exact ⟨x,hx,fun q hq hne => hh ⟨q,hq⟩ (fun e => hne (congrArg Subtype.val e))⟩

theorem measure_sum {p : AbsoluteValue L ℝ} (hp : IsNonarchimedean p)
    {x : L} (h : p x ≠ 1) : p (1+x) = max 1 (p x) := by
  rw [hp.add_eq_max_of_ne (fun z => by simp) (by rw [map_one]; exact h.symm),map_one]

variable [FiniteDimensional K L] [IsGalois K L]

/-- When no conjugate of q matches p, the absolute value of the same
base-field norm would be both one and strictly larger than one. -/
theorem conjugate (v : AbsoluteValue K ℝ) (hv : v.IsNontrivial)
    (p q : AbsoluteValue L ℝ) (hp : IsNonarchimedean p) (hq : IsNonarchimedean q)
    (ep : ∀ a, p (algebraMap K L a) = v a) (eq : ∀ a, q (algebraMap K L a) = v a) :
    ∃ σ : L ≃ₐ[K] L, ∀ x, q (σ x) = p x := by
  let G := L ≃ₐ[K] L
  let s := insert p ((Finset.univ.image (twist (K := K) p)) ∪
      (Finset.univ.image (twist (K := K) q)))
  have mem (r : AbsoluteValue L ℝ) (hr : r = p ∨ r = q) (σ : G) : twist r σ ∈ s := by
    apply Finset.mem_insert_of_mem
    rcases hr with rfl|rfl
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ))
  obtain ⟨a,ha⟩ := hv.exists_abv_gt_one
  have same (r : s) : r.val (algebraMap K L a) = p (algebraMap K L a) := by
    rw [ep]
    rcases Finset.mem_insert.mp r.property with h|h
    · rw [h,ep]
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨σ,_,he⟩ := Finset.mem_image.mp h
      rw [← he]
      change p (σ (algebraMap K L a)) = _
      rw [σ.commutes,ep]
    · obtain ⟨σ,_,he⟩ := Finset.mem_image.mp h
      rw [← he]
      change q (σ (algebraMap K L a)) = _
      rw [σ.commutes,eq]
  obtain ⟨x,hx,small⟩ := separate s ⟨p,Finset.mem_insert_self ..⟩
    (a := algebraMap K L a) (show 1 < p (algebraMap K L a) by rwa [ep]) same
  change 1 < p x at hx
  by_contra h
  have low (σ : G) : q (σ x) < 1 :=
    small _ (mem q (.inr rfl) σ) (fun e => h ⟨σ,fun y => congrArg (fun r : AbsoluteValue L ℝ => r y) e⟩)
  have high (σ : G) : p (σ x) ≠ 1 := by
    by_cases e : twist p σ = p
    · change twist p σ x ≠ 1
      rw [e]
      exact hx.ne'
    exact (small _ (mem p (.inl rfl) σ) e).ne
  have prodEq : (∏ σ : G, q (σ (1+x))) = ∏ σ : G, p (σ (1+x)) := by
    rw [← map_prod, ← map_prod, ← Algebra.norm_eq_prod_automorphisms K, eq, ep]
  have one (σ : G) : q (σ (1+x)) = 1 := by
    rw [map_add,map_one,measure_sum hq (low σ).ne,max_eq_left (low σ).le]
  have lt : (∏ σ : G, q (σ (1+x))) < ∏ σ : G, p (σ (1+x)) := by
    refine Finset.prod_lt_prod₀ (fun σ _ => by rw [one]; exact zero_lt_one) ?_ ?_
    · intro σ _
      rw [one,map_add,map_one,measure_sum hp (high σ)]
      exact le_max_left ..
    · refine ⟨(1 : L ≃ₐ[K] L),Finset.mem_univ _,?_⟩
      rw [one]
      change 1 < p (1+x)
      rw [measure_sum hp hx.ne']
      exact hx.trans_le (le_max_right ..)
  exact lt.ne prodEq

end FLT215.Align

#print axioms FLT215.Align.normalized
#print axioms FLT215.Align.separate
#print axioms FLT215.Align.conjugate
