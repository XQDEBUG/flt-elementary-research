import ExtensionRules215
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Limit
import Mathlib.FieldTheory.Galois.GaloisClosure

/-! Exhaust a Galois extension by its finite normal subfields. A single
ultrafilter is used for all tables. Only the base restriction of the
intermediate prices has to agree. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Extension
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor Filter
open scoped Classical

variable {K A S : Type} [Field K] [Field A] [Algebra K A]
  {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}

namespace Exhaust

def project (F : FiniteGaloisIntermediateField K A) (x : A) : F :=
  if h : x ∈ F.toIntermediateField then ⟨x,h⟩ else 0

theorem project_base (F : FiniteGaloisIntermediateField K A) (x : K) :
    project F (algebraMap K A x) = algebraMap K F x := by
  rw [project, dite_eq_left (F.toIntermediateField.algebraMap_mem x)]
  rfl

def restrictAV (p : AbsoluteValue A ℝ) (F : FiniteGaloisIntermediateField K A) :
    AbsoluteValue F ℝ where
  toFun x := p (x : A)
  map_mul' x y := map_mul p (x : A) (y : A)
  nonneg' x := p.nonneg _
  eq_zero' x := p.eq_zero.trans ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
  add_le' x y := p.add_le (x : A) (y : A)

variable [IsGalois K A]

def along (K A : Type) [Field K] [Field A] [Algebra K A] :
    Ultrafilter (FiniteGaloisIntermediateField K A) := Ultrafilter.of atTop

theorem captures (x : A) :
    ∀ᶠ F : FiniteGaloisIntermediateField K A in along K A, (project F x : A) = x := by
  have h := (eventually_ge_atTop (FiniteGaloisIntermediateField.adjoin K ({x} : Set A))).filter_mono
    (Ultrafilter.of_le atTop)
  refine h.mono fun F hF => ?_
  rw [project, dite_eq_left (FiniteGaloisIntermediateField.adjoin_simple_le_iff.mp hF)]

theorem model : Price.Model (along K A) (project (K := K) (A := A)) where
  zero := (captures 0).mono fun _ h => Subtype.ext h
  one := (captures 1).mono fun _ h => Subtype.ext h
  add x y := by
    filter_upwards [captures (K := K) x, captures (K := K) y, captures (K := K) (x+y)]
      with F hx hy h
    exact Subtype.ext (h.trans (congrArg₂ (· + ·) hx hy).symm)
  mul x y := by
    filter_upwards [captures (K := K) x, captures (K := K) y, captures (K := K) (x*y)]
      with F hx hy h
    exact Subtype.ext (h.trans (congrArg₂ (· * ·) hx hy).symm)

theorem tracks (p : AbsoluteValue A ℝ) :
    Price.Tracks (along K A : Filter (FiniteGaloisIntermediateField K A))
      (project (K := K)) (restrictAV p (K := K)) p :=
  fun x => (captures (K := K) x).mono fun _ h => congrArg p h

end Exhaust

open Exhaust

/-- At a prescribed place of an arbitrary Galois extension, with all
old tables retained simultaneously on the finite site set. -/
theorem galois_finite_sites [Fintype S] [Nonempty S] [IsGalois K A]
    (R : Price W v) (p : AbsoluteValue A ℝ) (hp : IsNonarchimedean p)
    (ep : ∀ x : K, p (algebraMap K A x) = v x) :
    ∃ Q : Price W p, ∀ {Z : Type} [Finite Z] (L : Layout S Z) (T : Z → K),
      Q.val L (algebraMap K A ∘ T) = R.val L T := by
  have get (F : FiniteGaloisIntermediateField K A) :=
    finite_prescribed R (restrictAV p F) (fun x y => hp (x : A) (y : A)) (fun x => ep x)
  choose P hP using get
  obtain ⟨Q, hQ⟩ := (model (K := K) (A := A)).price_limit (tracks p) P
  refine ⟨Q, ?_⟩
  intro Z _ L T
  refine tendsto_nhds_unique_of_eventuallyEq (hQ L (algebraMap K A ∘ T))
    tendsto_const_nhds (.of_forall fun F => ?_)
  have he : project F ∘ (algebraMap K A ∘ T) = algebraMap K F ∘ T :=
    funext fun z => project_base F (T z)
  exact (congrArg ((P F).val L) he).trans (hP F L T)

end FLT215.Extension

#print axioms FLT215.Extension.Exhaust.model
#print axioms FLT215.Extension.Exhaust.tracks
#print axioms FLT215.Extension.galois_finite_sites
