import GridFinite215
import MovingRear215
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Finite.Basic

/-! Use the same coefficient catalogue before and after taking a sample limit. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open GridFinite Filter Topology Set
open scoped Classical

variable {K X : Type} [Field K] [IsAlgClosed K] {v : AbsoluteValue K ℝ} {s D : ℕ}

open Polynomial in
theorem infinite_residue (h : IsNonarchimedean v) : Infinite (Residue h) := by
  refine ⟨fun hf => ?_⟩
  let _ := Fintype.ofFinite (Residue h)
  let q := Fintype.card (Residue h)
  have hq : 1 < q := Fintype.one_lt_card
  let f : Polynomial K := Polynomial.X ^ q - Polynomial.X - C 1
  have hn : f.natDegree = q := by
    unfold f
    rw [natDegree_sub_C, FiniteField.X_pow_card_sub_X_natDegree_eq K hq]
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root f (by
    intro he
    have hz : f.natDegree ≤ 0 := natDegree_le_of_degree_le (by rw [he, Nat.cast_zero])
    omega)
  simp only [f, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx
  have hi : v x ≤ 1 := by
    by_contra! ht
    have hm := h x 1
    rw [map_one, max_eq_left ht.le, add_comm, ← sub_eq_iff_eq_add.mp hx, map_pow] at hm
    exact (pow_lt_pow_right₀ ht hq).not_ge (by simpa using hm)
  let y : integers h := ⟨x,hi⟩
  have hy : y ^ q - y = 1 := by
    apply (integers h).subtype_injective
    rw [map_sub, map_pow, map_one]
    exact hx
  have hr := congrArg (IsLocalRing.residue (integers h)) hy
  rw [map_sub,map_pow,map_one,FiniteField.pow_card,sub_self] at hr
  exact zero_ne_one hr

theorem rational_weight {a : K} (ha : a ≠ 0) (q : ℚ) :
    ∃ b : K, b ≠ 0 ∧ -Real.log (v b) = (q : ℝ) * (-Real.log (v a)) := by
  obtain ⟨b,he⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ q.num) q.den_pos
  have hb : b ≠ 0 := by
    intro hz
    rw [hz, zero_pow q.den_pos.ne'] at he
    exact zpow_ne_zero _ ha he.symm
  have hl := congrArg (fun x => Real.log (v x)) he
  rw [map_pow, map_zpow₀, Real.log_pow, Real.log_zpow] at hl
  refine ⟨b,hb,?_⟩
  rw [Rat.cast_def, div_mul_eq_mul_div, eq_div_iff (Nat.cast_pos.mpr q.den_pos : (0:ℝ) < _).ne']
  linarith only [hl]

def attainable (v : AbsoluteValue K ℝ) (s : ℕ) : Set (Fin s → ℝ) :=
  {w | ∃ b, (∀ j, b j ≠ 0) ∧ weight v b = w}

theorem attainable_dense (hv : v.IsNontrivial) (s : ℕ) : Dense (attainable v s) := by
  obtain ⟨a,ha,ht⟩ := hv.exists_abv_lt_one
  have hc := (neg_pos.mpr (Real.log_neg (v.pos ha) ht)).ne'
  refine (dense_scaled_rat_weights s hc).mono ?_
  rintro _ ⟨q,rfl⟩
  choose b hb he using fun j => rational_weight (v := v) ha (q j)
  exact ⟨b,hb,funext he⟩

variable [Finite X] {F : X → Poly K s} {V : Finset Plane → ℝ} {t : Finset Plane}
  (M : Layout Plane X) (hf : F ≠ 0) (hd : Degree F D) (hc : ∀ x m, Cyclo ((F x).coeff m))
  (Q : Price V v) (hv : v.IsNontrivial) (ht : t.Nonempty) (hl : M.supp ⊆ t)

include hv ht hl in
theorem polynomial_grid :
    let B := weightedScores (catalog M hf hd hc) (powers M hf hd hc) Q.toFlexPrice
    ∃ p : (Fin s → ℝ) → ℝ, Continuous p ∧ TendstoUniformly B p atTop ∧
      (∀ w, GridLimit (fun k => B k w) (gridError (V t) s D) (p w)) ∧
      (∀ b, (∀ j, b j ≠ 0) → p (weight v b) = center Q.toFlexPrice M F b) ∧
      ∀ u w, |p u - p w| ≤ (D : ℝ) * ∑ j, |u j - w j| := by
  let _ := infinite_residue Q.ultra
  intro B
  obtain ⟨p,hp,hu,hg⟩ := real_weight_grid (catalog M hf hd hc) (powers M hf hd hc)
    Q.toFlexPrice (V t) D (attainable_dense hv s) (grid M hf hd hc Q ht hl (fun _ hw => hw))
  refine ⟨p,hp,hu,hg,?_,?_⟩
  · intro b hb
    refine (hg _).eq_of_bound (gridError_tendsto _ _ _) (fun k hk => ?_)
    change |weighted M hf hd hc Q.toFlexPrice k _ - _| ≤ _
    rw [weighted_eq]
    exact finite_grid Q ht hl hf hd hb hk
  · exact fun u w => weight_limit_variation _ _ Q.toFlexPrice
      (fun k _ => powers_le M hf hd hc k) u w (hg u).tendsto (hg w).tendsto

end FLT215.Tables

#print axioms FLT215.Tables.infinite_residue
#print axioms FLT215.Tables.rational_weight
#print axioms FLT215.Tables.attainable_dense
#print axioms FLT215.Tables.polynomial_grid
