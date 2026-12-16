import RawColumn215

/-! Change the lift separately at every recorded floor label. This is
an invertible integral floor operation at each finite row cutoff. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Polynomial
open scoped Classical

variable {V E S K R : Type} [Field K] [CommRing R] {m : ℕ}

theorem translate_row (u η a d : K) (i : Idx m) (j : ℕ) :
    (row u η (a + η*d) i.val).coeff j =
      ∑ k : Idx m, (row u η a i.val).coeff k.val * ((X + C d)^k.val).coeff j := by
  have he : row u η (a + η*d) i.val = (row u η a i.val).eval₂ C (X+C d) := by
    simp only [row,map_add,map_mul,eval₂_pow,eval₂_mul,eval₂_add,eval₂_C,eval₂_X]
    congr 1
    ring
  rw [he,eval₂_eq_sum_range' C ((row_degree u η a i.val).trans_lt i.isLt),
    ← Fin.sum_univ_eq_sum_range,finsetSum_coeff]
  exact Finset.sum_congr rfl fun _ _ => coeff_C_mul ..

variable {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
  (P : Price W v) (a b : S) [Finite V] [Finite E] (L : Layout S V) (T : V → E → K)
  (u η : K) (l l' : E → K)

theorem lift_le (d : E → K) (hd : ∀ e, v (d e) ≤ 1) (he : ∀ e, l' e = l e + η * d e)
    (m : ℕ) : P.val (L.prod (layout a b E m)) (column T u η l' m) ≤
      P.val (L.prod (layout a b E m)) (column T u η l m) := by
  refine P.val_le_of_pull_contract (Layout.atom a (Idx m))
    (fun z => (z.1.1,z.1.2.1,z.1.2.2.1,z.2))
    (fun z => ((X + C (d z.1.2.2.1))^z.2.val).coeff z.1.2.2.2.val) ?_ ?_ ?_ ?_
  · intro s x y h
    refine ⟨h.1.1,h.1.2.1,fun e => ?_⟩
    dsimp only
    rw [h.1.2.2 e,h.2 e]
  · apply Layout.At.pure (s := a)
    intro x y h
    dsimp only
    rw [h.1.2.2 rfl,h.2 rfl]
  · intro z
    rw [coeff_X_add_C_pow,map_mul,map_pow]
    exact (mul_le_of_le_one_right (pow_nonneg (v.nonneg _) _)
      (P.ultra.apply_natCast_le_one (by simp) (map_one v))).trans (pow_le_one₀ (v.nonneg _) (hd _))
  · rintro ⟨x,i,e,j⟩
    simp only [column,he,translate_row u η (l e) (d e) i,Finset.mul_sum,mul_assoc]

theorem lift_eq (d : E → K) (hd : ∀ e, v (d e) ≤ 1) (he : ∀ e, l' e = l e + η * d e)
    (m : ℕ) : gross P a b L T u η l' m = gross P a b L T u η l m := by
  have h := lift_le P a b L T u η l l' d hd he m
  have h' := lift_le P a b L T u η l' l (fun e => -d e)
    (fun e => by rw [map_neg_eq_map]; exact hd e) (fun e => by rw [he]; ring) m
  unfold gross FlexPrice.real
  rw [le_antisymm h h']

theorem quotient_lift (φ : R →+* K) (hφ : ∀ x, v (φ x) ≤ 1) (e : R) (f g : E → R)
    (h : ∀ x, Ideal.Quotient.mk (Ideal.span {e}) (f x) = Ideal.Quotient.mk _ (g x)) :
    gross P a b L T u (φ e) (φ ∘ f) = gross P a b L T u (φ e) (φ ∘ g) := by
  have he (x) : e ∣ f x - g x := by rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq,h]
  choose d hd using he
  funext m
  apply lift_eq P a b L T u (φ e) _ _ (φ ∘ d) (fun x => hφ _)
  intro x
  simp only [Function.comp_apply,← map_mul,← map_add,← hd,add_sub_cancel]

end FLT215.PowerShear

#print axioms FLT215.PowerShear.translate_row
#print axioms FLT215.PowerShear.lift_le
#print axioms FLT215.PowerShear.lift_eq
#print axioms FLT215.PowerShear.quotient_lift
