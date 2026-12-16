import RationalPrice215
import WindowRow215

/-! Injecting the variables into a larger family preserves the full set of
active coefficient scores at every power, including for cold prices. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.GridFinite
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open MvPolynomial Filter Entry
open scoped Classical

variable {A S X : Type} [Field A] {r s D : ℕ} (ι : Fin r ↪ Fin s)
  (w : Fin s → ℝ) {F : X → Poly A r} {v : AbsoluteValue A ℝ}

theorem cost_embed (d : Exp r) : cost w (d.mapDomain ι) = cost (w ∘ ι) d := by
  unfold cost
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι)) (fun j _ hj => by
    have h : j ∉ Set.range ι := fun ⟨i,hi⟩ => hj (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)
    rw [Finsupp.mapDomain_of_notMem_range d j h,Nat.cast_zero,mul_zero]),
    Finset.sum_image ι.injective.injOn]
  simp only [Function.comp_apply,Finsupp.mapDomain_apply_of_injective ι.injective]

theorem degree_embed (hd : Degree F D) : Degree (rename ι ∘ F) D := by
  intro x j
  apply degreeOf_le_iff.mpr
  intro m hm
  obtain ⟨u,rfl,hu⟩ := coeff_rename_ne_zero ι (F x) m (mem_support_iff.mp hm)
  by_cases hj : j ∈ Set.range ι
  · obtain ⟨a,rfl⟩ := hj
    rw [Finsupp.mapDomain_apply_of_injective ι.injective]
    exact degreeOf_le_iff.mp (hd x a) u (mem_support_iff.mpr hu)
  · rw [Finsupp.mapDomain_of_notMem_range u j hj]
    exact Nat.zero_le _

variable [Finite X] (P : FlexPrice S v) (L : Layout S X)

theorem terms_embed (hd : Degree F D) :
    Set.range (fun e : Active (rename ι ∘ F) D => P.real L (col (rename ι ∘ F) e.val) - charge w e.val) =
    Set.range (fun e : Active F D => P.real L (col F e.val) - charge (w ∘ ι) e.val) := by
  have he (e : Box r (D+1)) (b : Box s (D+1)) (h : (exponent e).mapDomain ι = exponent b) :
      col (rename ι ∘ F) b = col F e ∧ charge w b = charge (w ∘ ι) e := by
    constructor
    · funext x
      rw [col,Function.comp_apply,← h,coeff_rename_mapDomain ι ι.injective]
      rfl
    · change cost w (exponent b) = cost (w ∘ ι) (exponent e)
      rw [← h,cost_embed]
  ext z
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨x,hx⟩ := Function.ne_iff.mp b.property
    obtain ⟨m,hm,hn⟩ := coeff_rename_ne_zero ι (F x) (exponent b.val) hx
    obtain ⟨e,rfl⟩ := support_box (hd x) (mem_support_iff.mpr hn)
    obtain ⟨hc,hw⟩ := he e b.val hm
    exact ⟨⟨e,hc ▸ b.property⟩,congrArg₂ (· - ·) (congrArg (P.real L) hc.symm) hw.symm⟩
  · rintro ⟨e,rfl⟩
    obtain ⟨x,hx⟩ := Function.ne_iff.mp e.property
    have hn : (rename ι (F x)).coeff ((exponent e.val).mapDomain ι) ≠ 0 := by
      rw [coeff_rename_mapDomain ι ι.injective]
      exact hx
    obtain ⟨b,hb⟩ := support_box (degree_embed ι hd x) (mem_support_iff.mpr hn)
    obtain ⟨hc,hw⟩ := he e.val b hb.symm
    exact ⟨⟨b,hc.symm ▸ e.property⟩,congrArg₂ (· - ·) (congrArg (P.real L) hc) hw⟩

theorem score_embed (hd : Degree F D) (k : ℕ) :
    score P L (rename ι ∘ F) D k w = score P L F D k (w ∘ ι) := by
  have h : power (rename ι ∘ F) k = rename ι ∘ power F k := by
    funext x
    simp only [power,Function.comp_apply,map_prod]
  unfold score peak
  rw [h]
  exact congrArg (· / (k : ℝ)) (congrArg sSup (terms_embed ι w P (L.pow k) (power_degree hd k)))

theorem price_embed (hd : Degree F D) :
    polynomialPrice P L (rename ι ∘ F) D w = polynomialPrice P L F D (w ∘ ι) := by
  unfold polynomialPrice
  simp only [score_embed ι w P L hd]

end FLT215.Tables.GridFinite

#print axioms FLT215.Tables.GridFinite.cost_embed
#print axioms FLT215.Tables.GridFinite.degree_embed
#print axioms FLT215.Tables.GridFinite.terms_embed
#print axioms FLT215.Tables.GridFinite.score_embed
#print axioms FLT215.Tables.GridFinite.price_embed
