import FieldLimit215
import SiteLimit215

/-! Extension of an already specified price at an already specified place.
No new choice of the base price is made when the tables vary. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Extension
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor Filter
open scoped Classical

variable {K A S : Type} [Field K] [Field A] [Algebra K A]
  {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}

theorem galois_prescribed [Nonempty S] [IsGalois K A]
    (R : Price W v) (p : AbsoluteValue A ℝ) (hp : IsNonarchimedean p)
    (ep : ∀ x : K, p (algebraMap K A x) = v x) :
    ∃ Q : Price W p, ∀ {Z : Type} [Finite Z] (L : Layout S Z) (T : Z → K),
      Q.val L (algebraMap K A ∘ T) = R.val L T := by
  have get (s : Finset S) := galois_finite_sites
    (Sites.pull R (Subtype.val : Sites.carrier s → S)) p hp ep
  choose P hP using get
  let u := Ultrafilter.of (atTop : Filter (Finset S))
  obtain ⟨Q, hQ⟩ := Sites.varying_limit (W := W) u
    (fun s => Sites.pull (P s) (Sites.project s))
    (fun t => (Sites.widths t).mono fun s hs => congrArg W hs)
  refine ⟨Q, ?_⟩
  intro Z _ L T
  refine tendsto_nhds_unique_of_eventuallyEq (hQ L (algebraMap K A ∘ T))
    tendsto_const_nhds ?_
  filter_upwards [Sites.layouts L] with s hs
  exact (hP s (L.map (Sites.project s)) T).trans (congrArg (fun M => R.val M T) hs)

end FLT215.Extension

#print axioms FLT215.Extension.galois_prescribed
