import RetainedBatch215

/-! Compute the outputs inside the common finite ring. A choice of lifts
need not preserve arithmetic, so lift coefficients separately and perform
the comparison only after reduction. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Jet
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Tables.GridFinite Tables.GridFinite.Precision MvPolynomial
open scoped Classical

variable {I Y V S K : Type} [Field K] {v : AbsoluteValue K ℝ} {hv : IsNonarchimedean v}
  {η : integers hv} (F : SectionData η)

def representatives (f : MvPolynomial I F.B) : MvPolynomial I (integers hv) :=
  ∑ m ∈ f.support, monomial m (F.lift (f.coeff m))

theorem representative_coeff (f : MvPolynomial I F.B) (m : I →₀ ℕ) :
    (representatives F f).coeff m = F.lift (f.coeff m) := by
  rw [representatives,coeff_sum,Finset.sum_eq_single m]
  · simp [coeff_monomial]
  · intro k _ hk
    simp [coeff_monomial,hk,Ne.symm hk]
  · intro hm
    simp [coeff_monomial,notMem_support_iff.mp hm,F.zero]

theorem representatives_eval (f : MvPolynomial I F.B) (x : I → F.B) :
    η ∣ F.lift (eval x f) - eval (F.lift ∘ x) (representatives F f) := by
  have eq : MvPolynomial.map (reduce η) (representatives F f) = MvPolynomial.map F.B.subtype f := by
    ext m
    rw [coeff_map,representative_coeff,coeff_map,F.right]
    rfl
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq]
  change reduce η (F.lift (eval x f)) = reduce η (eval _ _)
  rw [F.right,eval₂_comp,← eval_map,eq,eval_map]
  change F.B.subtype (eval x f) = _
  rw [eval₂_comp]
  have he : reduce η ∘ (F.lift ∘ x) = F.B.subtype ∘ x := funext fun i => F.right (x i)
  rw [he]

variable [Fintype I] (u : I → K) (s : I → ℝ) (w : K) (t : ℝ)

def Fits (f : MvPolynomial I F.B) := ∀ m ∈ f.support, (∑ i, (m i : ℝ) * s i) ≤ t

theorem weighted_representatives (hu : ∀ i, v (u i) = Real.exp (-s i))
    (hw : v w = Real.exp (-t)) (f : MvPolynomial I F.B) (hf : Fits F s t f) :
    Weighted hv u w (representatives F f) := by
  intro m hm
  have hm' : m ∈ f.support := by
    by_contra hn
    exact mem_support_iff.mp hm (by rw [representative_coeff,notMem_support_iff.mp hn,F.zero])
  rw [map_mul]
  refine (mul_le_of_le_one_right (v.nonneg _) ((representatives F f).coeff m).property).trans ?_
  rw [hw,map_prod]
  simp only [map_pow,hu,← Real.exp_nat_mul,← Real.exp_sum,mul_neg,Finset.sum_neg_distrib]
  exact Real.exp_le_exp.mpr (neg_le_neg (hf m hm'))

def source (x : Y → I → F.B) (hu : ∀ i, 0 < v (u i)) (hs : ∀ i, v (u i) < 1) :
    Queries hv Y where
  I := I
  col i := ⟨u i,hu i,hs i,fun y => F.lift (x y i)⟩

def output (x : Y → I → F.B) (hw : 0 < v w) (hw' : v w < 1) (f : MvPolynomial I F.B) :
    Request hv Y := ⟨w,hw,hw',fun y => F.lift (eval (x y) f)⟩

theorem supplies_eval (x : Y → I → F.B) (hu : ∀ i, 0 < v (u i)) (hs : ∀ i, v (u i) < 1)
    (hw : 0 < v w) (hw' : v w < 1) (huv : ∀ i, v (u i) = Real.exp (-s i))
    (hwv : v w = Real.exp (-t)) (f : MvPolynomial I F.B) (hf : Fits F s t f) :
    (source F u x hu hs).Supplies η (output F w x hw hw' f) :=
  ⟨representatives F f,weighted_representatives F u s w t huv hwv f hf,
    fun y => representatives_eval F f (x y)⟩

end FLT215.PowerShear.Jet

#print axioms FLT215.PowerShear.Jet.representative_coeff
#print axioms FLT215.PowerShear.Jet.representatives_eval
#print axioms FLT215.PowerShear.Jet.weighted_representatives
#print axioms FLT215.PowerShear.Jet.supplies_eval
