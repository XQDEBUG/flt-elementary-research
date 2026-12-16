import RectangleLimit215
import LiftTranslation215

/-! Extract one column from a rectangle with heterogeneous labels and
cutoffs. The remaining columns may already have been corrected. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Rectangle
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {I S V K : Type} [Fintype I] [Field K]
  {E : I → Type} {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
  (a b : I → S) (T : V → (∀ i, E i) → K) (u η : I → K)
  (l : ∀ i, E i → K) (n : I → ℕ) (i : I)

def replace (z : (V × Rows E n) × Slot (E i) (n i)) : V × Rows E n :=
  (z.1.1,Function.update z.1.2 i z.2)

def other (z : V × Rows E n) (e : E i) : K :=
  T z.1 (Function.update (fun j => (z.2 j).2.1) i e) *
    ∏ j ∈ Finset.univ.erase i, (row (u j) (η j) (l j (z.2 j).2.1)
      (z.2 j).1.val).coeff (z.2 j).2.2.val

theorem other_ne (hT : T ≠ 0) : other T u η l n i ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hx
  let z : Rows E n := fun j => (0,y j,0)
  intro h
  have e := congrFun (congrFun h (x,z)) (y i)
  have he : Function.update (fun j => (z j).2.1) i (y i) = y := Function.update_eq_self i y
  rw [other,he] at e
  exact hy (by simpa [z,row] using e)

variable {η' : I → K} {l' : ∀ j, E j → K}
  (hη : ∀ j, j ≠ i → η' j = η j) (hl : ∀ j, j ≠ i → l' j = l j)

include hη hl in
theorem extract (z : (V × Rows E n) × Slot (E i) (n i)) :
    column (other T u η l n i) (u i) (η' i) (l' i) (n i) z =
      table T u η' l' n (replace n i z) := by
  let y := (replace n i z).2
  have hi : y i = z.2 := by simp [y,replace]
  have ho (j) (hj : j ≠ i) : y j = z.1.2 j := Function.update_of_ne hj ..
  have he : (fun j => (y j).2.1) = Function.update (fun j => (z.1.2 j).2.1) i z.2.2.1 := by
    funext j
    by_cases hj : j = i
    · subst j; rw [hi,Function.update_self]
    · rw [ho j hj,Function.update_of_ne hj]
  let f (j : I) := (row (u j) (η' j) (l' j (y j).2.1) (y j).1.val).coeff (y j).2.2.val
  change _ = T z.1.1 (fun j => (y j).2.1) * ∏ j, f j
  rw [he,← Finset.prod_erase_mul _ f (Finset.mem_univ i),← mul_assoc]
  unfold column other
  refine congrArg₂ (· * ·) (congrArg (_ * ·) ?_) ?_
  · exact Finset.prod_congr rfl fun j hj => by
      have h := (Finset.mem_erase.mp hj).1
      simp only [f,ho j h,hη j h,hl j h]
  · simp only [f,hi]

variable [Finite V] [∀ j, Finite (E j)] (P : Price W v) (L : Layout S V)

include hη hl in
theorem amount_extract :
    amount P a b L T u η' l' n =
      gross P (a i) (b i) (L.prod (sites a b E n)) (other T u η l n i)
        (u i) (η' i) (l' i) (n i) := by
  let N := L.prod (sites a b E n)
  let M := layout (a i) (b i) (E i) (n i)
  have hr : (N.prod M).Local N (replace (E := E) (V := V) n i) := by
    intro s x y h
    refine ⟨h.1.1,fun j => ?_⟩
    dsimp only [replace]
    by_cases hj : j = i
    · subst j; rw [Function.update_self,Function.update_self]; exact h.2
    · rw [Function.update_of_ne hj,Function.update_of_ne hj]; exact h.1.2 j
  let take (z : V × Rows E n) := (z,z.2 i)
  have ht : N.Local (N.prod M) take := fun _ _ _ h => ⟨h,h.2 i⟩
  unfold amount gross FlexPrice.real
  apply congrArg (fun x : WithBot ℝ => x.unbotD 0)
  refine le_antisymm (P.val_le_of_pull ht ?_) (P.val_le_of_pull hr (extract T u η l n i hη hl))
  intro z
  rw [extract T u η l n i hη hl]
  simp [replace,take]

end FLT215.PowerShear.Rectangle

#print axioms FLT215.PowerShear.Rectangle.other_ne
#print axioms FLT215.PowerShear.Rectangle.extract
#print axioms FLT215.PowerShear.Rectangle.amount_extract
