import CommonLift215

/-! The two integral polynomial substitutions for a retained output.
The floor correction depends on the lifts. The weighted polynomial at
the target is the same for all assignments, powers and retained rows. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Jet
open Tables.GridFinite Tables.GridFinite.Precision MvPolynomial
open scoped Classical

variable {I J R K : Type} [CommRing R] [Field K]

def perturb (η : R) (x : I → R) (z : I → MvPolynomial J R) (i : I) : MvPolynomial J R :=
  C (x i) + C η * z i

theorem floor_carry (η : R) (x : I → R) (y : R) (f : MvPolynomial I R)
    (h : η ∣ y - eval x f) (z : I → MvPolynomial J R) :
    ∃ d : MvPolynomial J R, C y = eval₂Hom C (perturb η x z) f + C η * d := by
  let q := Ideal.Quotient.mk (Ideal.span ({η} : Set R))
  have hq (a : R) : q a = 0 ↔ η ∣ a := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hz : q η = 0 := (hq _).mpr dvd_rfl
  have he : q y = q (eval x f) := sub_eq_zero.mp (by rw [← map_sub]; exact (hq _).mpr h)
  have hmap : MvPolynomial.map q (eval₂Hom C (perturb η x z) f) =
      C (q (eval x f)) := by
    clear he h
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => simp only [map_add,hf,hg]
    | mul_X f i hf => simp only [map_mul,hf,eval₂Hom_X',eval_X,perturb,map_add,map_C,hz,
        C_0,zero_mul,add_zero]
  have hd : C η ∣ C y - eval₂Hom C (perturb η x z) f := by
    rw [C_dvd_iff_map_hom_eq_zero q η hq,map_sub,hmap,map_C,he,sub_self]
  obtain ⟨d,hd⟩ := hd
  exact ⟨d,(sub_eq_iff_eq_add.mp hd).trans (add_comm _ _)⟩

variable {v : AbsoluteValue K ℝ} {hv : IsNonarchimedean v} {η : integers hv}

theorem section_carry (D : SectionData η) (x : I → D.B) (y : D.B)
    (f : MvPolynomial I (integers hv))
    (h : eval₂Hom (reduce η) (fun i => (x i).val) f = y.val)
    (z : I → MvPolynomial J (integers hv)) :
    ∃ d : MvPolynomial J (integers hv),
      C (D.lift y) = eval₂Hom C (perturb η (D.lift ∘ x) z) f + C η * d := by
  apply floor_carry
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq]
  change reduce η (D.lift y) = reduce η (eval (D.lift ∘ x) f)
  rw [D.right,← h]
  clear h
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf => simp only [map_mul,hf,eval₂Hom_X',eval_X,Function.comp_apply,D.right]

variable [Fintype I]

def Weighted (hv : IsNonarchimedean v) (u : I → K) (w : K) (f : MvPolynomial I (integers hv)) :=
  ∀ m ∈ f.support, v (w * (f.coeff m).val) ≤ v (∏ i, u i ^ m i)

theorem target_polynomial (u : I → K) (w : K) (f : MvPolynomial I (integers hv))
    (hu : ∀ i, u i ≠ 0) (hf : Weighted hv u w f) :
    ∃ g : MvPolynomial I (integers hv), ∀ {J : Type} (x : I → MvPolynomial J K),
      eval₂Hom (C.comp (integers hv).subtype) (fun i => C (u i) * x i) g =
        C w * eval₂Hom (C.comp (integers hv).subtype) x f := by
  let φ := (integers hv).subtype
  have term (m : I →₀ ℕ) : ∃ a : integers hv, φ a * (∏ i, u i ^ m i) = w * φ (f.coeff m) := by
    by_cases hm : m ∈ f.support
    · have hn : (∏ i, u i ^ m i) ≠ 0 := Finset.prod_ne_zero_iff.mpr
        (fun i _ => pow_ne_zero (m i) (hu i))
      refine ⟨⟨w * φ (f.coeff m) / (∏ i, u i ^ m i),?_⟩,div_mul_cancel₀ _ hn⟩
      change v (_ / _) ≤ 1
      rw [map_div₀,div_le_one (v.pos hn)]
      exact hf m hm
    · exact ⟨0,by rw [notMem_support_iff.mp hm,map_zero,zero_mul,mul_zero]⟩
  choose a ha using term
  refine ⟨∑ m ∈ f.support, monomial m (a m),?_⟩
  intro J x
  rw [map_sum,coe_eval₂Hom _ x,eval₂_eq',Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval₂Hom_monomial, Finsupp.prod_pow, RingHom.comp_apply, RingHom.comp_apply]
  simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, ← mul_assoc, ← map_mul]
  exact congrArg (fun t => C t * ∏ i, x i ^ m i) (ha m)

end FLT215.PowerShear.Jet

#print axioms FLT215.PowerShear.Jet.floor_carry
#print axioms FLT215.PowerShear.Jet.section_carry
#print axioms FLT215.PowerShear.Jet.target_polynomial
