import Kernel215

/-! Full labels at one site, including a possibly correlated witness. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Witness
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {S V Y Z K : Type} [AddCommGroup Y] [AddCommGroup Z] [Field K]

def full (a : Z) (i : Y) (x : Z × Y) : K := if x = (a,i) then 1 else 0

def permKernel (w : ((Z × Y) × (Z × Y)) × ((Z × Y) × (Z × Y))) : K :=
  if w.2 = (w.1.1, w.1.1 + w.1.2) then 1 else 0

theorem full_pure (s : S) :
    let M := Layout.atom s (Z × Y)
    ((M.prod M).prod (M.prod M)).Pure (permKernel (K := K)) := by
  intro M
  apply Layout.At.pure (s := s)
  intro x y h
  exact congrArg (permKernel (K := K)) (Prod.ext (Prod.ext (h.1.1 rfl) (h.1.2 rfl))
    (Prod.ext (h.2.1 rfl) (h.2.2 rfl)))

theorem full_implements [Fintype Z] [Fintype Y] :
    Implements (full (Z := Z) (Y := Y) (K := K)) full permKernel := by
  intro a b i j y
  rw [Fintype.sum_eq_single ((a,i),(b,j))]
  · simp only [full,permKernel,if_true,one_mul,Prod.mk_add_mk]
    by_cases h : y.1 = (a,i) <;> simp [Prod.ext_iff,h] at h ⊢ <;> grind
  · intro x hx
    by_cases ha : x.1 = (a,i)
    · have hb : x.2 ≠ (b,j) := fun h => hx (Prod.ext ha h)
      simp [full,hb]
    · simp [full,ha]

theorem full_retained [Finite V] [Finite Y] [Finite Z]
    {v : AbsoluteValue K ℝ} (P : FlexPrice S v) (s : S) (L : Layout S V)
    (B : Layout S Y) (old : V → K) (f g : V → Z) (h : V → Y)
    (add : ∀ t a b c d, B.rel t a b → B.rel t c d → B.rel t (a+c) (b+d))
    (hh : L.Local B h) :
    let M := Layout.atom s (Z × Y)
    P.val ((L.prod B).prod (M.prod M)) (pairBody old full f h (f+g)) =
      P.val ((L.prod B).prod (M.prod M)) (pairBody old full f h g) := by
  letI := Fintype.ofFinite Z
  letI := Fintype.ofFinite Y
  intro M
  refine retained_shear P L B M old full f h g add hh permKernel (full_pure s) ?_
    full_implements
  intro w
  unfold permKernel
  split <;> simp

end FLT215.Witness

#print axioms FLT215.Witness.full_pure
#print axioms FLT215.Witness.full_implements
#print axioms FLT215.Witness.full_retained
