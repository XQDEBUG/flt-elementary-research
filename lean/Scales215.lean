import Joint215

/-! Draws for integral tables at several temperatures. The space of
prices may quantify over every finite type and hence live in Type 1.
Only its compact finite-dimensional image is needed for separation. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open Set
open scoped Classical

universe u v
variable {Ω : Type u} {T : Type v} {I V : Type} [Fintype I]

structure Mixture (Ω : Type u) (m : ℕ) where
  n : ℕ
  size : n ≤ m
  weight : Fin n → ℝ
  pos : ∀ d, 0 < weight d
  total : ∑ d, weight d = 1
  point : Fin n → Ω

def Mixture.mean {m : ℕ} (P : Mixture Ω m) (f : Ω → ℝ) : ℝ :=
  ∑ d, P.weight d * f (P.point d)

/-- A score may be a function on a large space. Obtain actual points
of that space by lifting the finitely many vectors picked in its image. -/
theorem finite_mixture [Nonempty I] (loss : T → Ω → ℝ)
    (zero : ∃ t, ∀ p, loss t p = 0)
    (add : ∀ x y, ∃ z, ∀ p, loss z p = loss x p + loss y p)
    (win : ∀ x, ∃ p, loss x p ≤ 0) (X : I → T)
    (hc : IsCompact (range (fun p i => loss (X i) p))) :
    ∃ P : Mixture Ω (Fintype.card I), ∀ i, P.mean (loss (X i)) ≤ 0 := by
  let f (p : Ω) (i : I) := loss (X i) p
  let R := range f
  have eq : range (fun y : R => y.val) = R := Subtype.range_val
  have h : ∀ n : I → ℕ, ∃ y : R, ∑ i, (n i : ℝ) * y.val i ≤ 0 := by
    intro n
    obtain ⟨e, he⟩ := zero
    choose mul hmul using add
    have pow (i : I) (k : ℕ) : ∃ z, ∀ p, loss z p = k * loss (X i) p := by
      induction k with
      | zero => exact ⟨e,fun p => by simp [he]⟩
      | succ k ih =>
        obtain ⟨z,hz⟩ := ih
        exact ⟨mul z (X i), fun p => by rw [hmul,hz,Nat.cast_succ,add_mul,one_mul]⟩
    have prod (s : Finset I) : ∃ z, ∀ p, loss z p = ∑ i ∈ s, (n i : ℝ) * f p i := by
      induction s using Finset.induction_on with
      | empty => exact ⟨e,fun p => by simp [he]⟩
      | insert i s hi ih =>
        obtain ⟨x,hx⟩ := pow i (n i)
        obtain ⟨y,hy⟩ := ih
        exact ⟨mul x y, fun p => by rw [hmul,hx,hy,Finset.sum_insert hi]⟩
    obtain ⟨z,hz⟩ := prod Finset.univ
    obtain ⟨p,hp⟩ := win z
    exact ⟨⟨f p,mem_range_self _⟩,(hz p).symm.trans_le hp⟩
  obtain ⟨D,_,w,y,hs,hw,ht,hle⟩ := integer_mixture (fun y : R => y.val)
    (by rw [eq]; exact hc) h
  choose p hp using fun d => (y d).property
  let e := (Fintype.equivFin D).symm
  refine ⟨⟨Fintype.card D,hs,w ∘ e,fun d => hw _,(e.sum_comp w).trans ht,p ∘ e⟩,fun i => ?_⟩
  have hsum := (e.sum_comp (fun d => w d * f (p d) i))
  refine hsum.trans_le ?_
  simp only [hp]
  exact hle i

variable [Fintype V]

/-- Use the common draw at temperature one, with the given weights of
the finite places. Each test has its own strictly positive temperature.
The same `base` is used before and after the dilation. -/
theorem multiscale [Nonempty I] (loss : T → Ω → ℝ)
    (zero : ∃ t, ∀ p, loss t p = 0)
    (add : ∀ x y, ∃ z, ∀ p, loss z p = loss x p + loss y p)
    (win : ∀ x, ∃ p, loss x p ≤ 0) (X : I → T)
    (hc : IsCompact (range (fun p i => loss (X i) p)))
    (mass : V → ℝ) (temp base arch : I → ℝ) (ht : ∀ i, 0 < temp i)
    (cold : T → ℝ) (price : Ω → V → T → ℝ)
    (hom : ∀ i, cold (X i) = (temp i)⁻¹ * base i)
    (eq : ∀ i p, loss (X i) p =
      (∑ v, mass v * (cold (X i) - price p v (X i))) - arch i) :
    ∃ P : Mixture Ω (Fintype.card I), ∀ i,
      P.mean (fun p => ∑ v, mass v * (base i - temp i * price p v (X i))) ≤
        temp i * arch i := by
  obtain ⟨P,hP⟩ := finite_mixture loss zero add win X hc
  refine ⟨P,fun i => ?_⟩
  have h (p : Ω) : (∑ v, mass v * (base i - temp i * price p v (X i))) =
      temp i * (loss (X i) p + arch i) := by
    rw [eq, sub_add_cancel, hom, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mul_left_comm (temp i) (mass v), mul_sub (temp i),
      ← mul_assoc (temp i) (temp i)⁻¹, mul_inv_cancel₀ (ht i).ne', one_mul]
  unfold Mixture.mean
  simp only [h, mul_left_comm (P.weight _) (temp i), ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (ht i).le
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P.total, one_mul]
  exact add_le_of_nonpos_left (hP i)

/-- A single auxiliary approximation controls every signed comparison.
The loss is paid once for each occurrence on the original list. -/
theorem reference_error (P : Ω) (loss : I → Ω → ℝ) (c : I → ℝ) (M ε : ℝ)
    (hm : 0 ≤ M) (hc : ∀ i, |c i| ≤ M) (hn : ∀ i, 0 ≤ loss i P)
    (hs : ∑ i, loss i P ≤ ε) : |∑ i, c i * loss i P| ≤ M * ε := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hm)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (hn i)]
  exact mul_le_mul_of_nonneg_right (hc i) (hn i)

end FLT215

#print axioms FLT215.finite_mixture
#print axioms FLT215.multiscale
#print axioms FLT215.reference_error
