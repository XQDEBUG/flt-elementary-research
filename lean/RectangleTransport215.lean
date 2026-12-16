import RectangleComparison215
import PrecisionBridge215

/-! Transport rectangular arrays without changing the sites, the old
tensor or the degree vector. Representatives may change independently. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Rectangle
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Tables.GridFinite Tables.GridFinite.Precision
open scoped Classical

variable {I V S K B : Type} [Fintype I] [Finite V] [Field K] [Field B]
  {E : I → Type} [∀ i, Finite (E i)] {W : Finset S → ℝ}
  {v : AbsoluteValue K ℝ} {w : AbsoluteValue B ℝ}
  (P : Price W v) (Q : Price W w) (a b : I → S) (L : Layout S V)
  (T : V → (∀ i, E i) → K) (u η : I → K) (l l' : ∀ i, E i → K) (n : I → ℕ)

theorem change_representatives (d : ∀ i, E i → K) (hd : ∀ i x, v (d i x) ≤ 1)
    (he : ∀ i x, l' i x = l i x + η i * d i x) :
    amount P a b L T u η l' n = amount P a b L T u η l n := by
  let f (s : Finset I) (j : I) := if j ∈ s then l' j else l j
  have all (s : Finset I) : amount P a b L T u η (f s) n = amount P a b L T u η l n := by
    induction s using Finset.induction_on with
    | empty => simp [f]
    | @insert i s hi ih =>
      have h₀ := amount_extract a b T u η (f s) n i (η' := η) (l' := f s)
        (fun _ _ => rfl) (fun _ _ => rfl) P L
      have h₁ := amount_extract a b T u η (f s) n i (η' := η) (l' := f (insert i s))
        (fun _ _ => rfl) (fun j hj => by simp [f,hj]) P L
      rw [show f s i = l i by simp [f,hi]] at h₀
      rw [show f (insert i s) i = l' i by simp [f]] at h₁
      rw [← ih,h₀,h₁]
      exact lift_eq P _ _ _ _ _ _ _ _ (d i) (hd i) (he i) _
  simpa only [f,Finset.mem_univ,ite_true] using all Finset.univ

theorem change_residues {hv : IsNonarchimedean v} (t : integers hv)
    (x y : ∀ i, E i → integers hv) (h : ∀ i z, reduce t (x i z) = reduce t (y i z)) :
    amount P a b L T u (fun _ => t.val) (fun i z => (x i z).val) n =
      amount P a b L T u (fun _ => t.val) (fun i z => (y i z).val) n := by
  have ht (i : I) (z : E i) : t ∣ x i z - y i z := by
    rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq]
    exact h i z
  choose d hd using ht
  apply change_representatives _ _ _ _ _ _ _ _ _ _ (fun i z => (d i z).val)
    (fun i z => (d i z).property)
  intro i z
  exact congrArg Subtype.val (sub_eq_iff_eq_add'.mp (hd i z))

variable (φ : K →+* B)
  (preserve : ∀ {X : Type} [Finite X] (M : Layout S X) (f : X → K),
    Q.real M (φ ∘ f) = P.real M f)

include preserve in
theorem transport_amount :
    amount Q a b L (fun t y => φ (T t y)) (φ ∘ u) (φ ∘ η) (fun i z => φ (l i z)) n =
      amount P a b L T u η l n := by
  unfold amount
  rw [← preserve]
  congr 1
  funext z
  simp only [table,Function.comp_apply,row_binomial,map_mul,map_prod,map_pow,map_natCast]

include preserve in
theorem transport_zero (s t : S) (r e : K) (m : ℕ) :
    zeroCost Q s t (φ r) (φ e) m = zeroCost P s t r e m := by
  unfold zeroCost
  rw [← preserve]
  congr 1
  funext z
  simp only [diagonal,Function.comp_apply,apply_ite φ,map_mul,map_pow,map_zero]

include preserve in
theorem transport_bill : bill Q a b (φ ∘ u) (φ ∘ η) n = bill P a b u η n := by
  exact Finset.sum_congr rfl fun _ _ => transport_zero P Q φ preserve _ _ _ _ _

end FLT215.PowerShear.Rectangle

#print axioms FLT215.PowerShear.Rectangle.change_representatives
#print axioms FLT215.PowerShear.Rectangle.change_residues
#print axioms FLT215.PowerShear.Rectangle.transport_amount
#print axioms FLT215.PowerShear.Rectangle.transport_zero
#print axioms FLT215.PowerShear.Rectangle.transport_bill
