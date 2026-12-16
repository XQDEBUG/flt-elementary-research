import Prescribed215
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Choose a modulus above a nontrivial old one using only finite
extensions. On each fixed normal subfield all restrictions belong to
one finite orbit, so they stabilize along the same ultrafilter. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Extension.Exhaust
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor Filter
open scoped Classical

variable {K A : Type} [Field K] [Field A] [Algebra K A] [IsGalois K A]
  {v : AbsoluteValue K ℝ}

def back {E F : FiniteGaloisIntermediateField K A} (h : E ≤ F)
    (p : AbsoluteValue F ℝ) : AbsoluteValue E ℝ :=
  let f : E →ₐ[K] F := IntermediateField.inclusion h
  { toFun := fun x => p (f x)
    map_mul' := fun x y => by rw [map_mul, map_mul]
    nonneg' := fun _ => p.nonneg _
    eq_zero' := fun x => p.eq_zero.trans (map_eq_zero_iff f f.injective)
    add_le' := fun x y => by rw [map_add]; exact p.add_le _ _ }

theorem stabilize (hv : v.IsNontrivial)
    (p : ∀ F : FiniteGaloisIntermediateField K A, AbsoluteValue F ℝ)
    (hp : ∀ F, IsNonarchimedean (p F)) (ep : ∀ F x, p F (algebraMap K F x) = v x)
    (x : A) : ∃ a, ∀ᶠ F in along K A, p F (project F x) = a := by
  let E := FiniteGaloisIntermediateField.adjoin K ({x} : Set A)
  have hx : x ∈ E.toIntermediateField :=
    FiniteGaloisIntermediateField.adjoin_simple_le_iff.mp (le_refl E)
  let y : E := ⟨x,hx⟩
  have he : ∀ᶠ F in along K A, ∃ σ : E ≃ₐ[K] E, p F (project F x) = p E (σ y) := by
    filter_upwards [(eventually_ge_atTop E).filter_mono (Ultrafilter.of_le atTop)] with F hF
    let f : E →ₐ[K] F := IntermediateField.inclusion hF
    have ultra : IsNonarchimedean (back hF (p F)) := by
      intro a b
      change p F (f (a+b)) ≤ _
      rw [map_add]
      exact hp F (f a) (f b)
    have old (z : K) : back hF (p F) (algebraMap K E z) = v z := by
      change p F (f (algebraMap K E z)) = _
      rw [f.commutes, ep]
    obtain ⟨σ,hσ⟩ := Align.conjugate v hv _ _ ultra (hp E) old (ep E)
    refine ⟨σ,?_⟩
    rw [hσ, project, dite_eq_left (show x ∈ F.toIntermediateField from hF hx)]
    rfl
  obtain ⟨σ,hσ⟩ := Ultrafilter.eventually_exists_iff.mp he
  exact ⟨_,hσ⟩

theorem above (A : Type) [Field A] [Algebra K A] [IsGalois K A]
    (R : PlanePrice v) (hv : v.IsNontrivial) :
    ∃ p : AbsoluteValue A ℝ, IsNonarchimedean p ∧ ∀ x : K, p (algebraMap K A x) = v x := by
  let R₀ := Sites.pull R (fun _ : Unit => (0 : Plane))
  have get (F : FiniteGaloisIntermediateField K A) :
      ∃ q : AbsoluteValue F ℝ, IsNonarchimedean q ∧ ∀ x, q (algebraMap K F x) = v x := by
    obtain ⟨b,i,hi⟩ := Align.basis_one K F
    obtain ⟨q,hq,P,_⟩ := finite_extension R₀ b i hi
    exact ⟨q,P.ultra,hq⟩
  choose p hp ep using get
  obtain ⟨w,hw⟩ := (model (K := K) (A := A)).track_of_stable (stabilize hv p hp ep)
  refine ⟨w,?_,?_⟩
  · intro x y
    obtain ⟨F,hxy,hx,hy,ha⟩ := ((hw (x+y)).and ((hw x).and ((hw y).and
      ((model (K := K) (A := A)).add x y)))).exists
    rw [← hxy, ← hx, ← hy, ha]
    exact hp F _ _
  · intro x
    obtain ⟨F,hF⟩ := (hw (algebraMap K A x)).exists
    rw [← hF, project_base, ep]

end FLT215.Extension.Exhaust

#print axioms FLT215.Extension.Exhaust.stabilize
#print axioms FLT215.Extension.Exhaust.above
