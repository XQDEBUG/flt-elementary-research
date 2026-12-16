import ProjectedTest215
import PolynomialPrice215

/-! The specified root substitution acts on the original label set.
Every coefficient of every tensor power inherits the same local action. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables.GridFinite
open scoped Classical NumberField

variable {A : Type} [Field A]

structure LabelTable (K : Type) [Field K] [NumberField K] [Algebra K A]
    (ζ : A) (M : ℕ) [NeZero M] (X : Type) (r : ℕ) where
  layout : Layout Plane X
  raw : X → MvPolynomial (Fin r) (Polynomial (𝓞 K))
  perm : (ZMod M)ˣ → Equiv.Perm X
  local_perm : ∀ h, layout.Local layout (perm h)
  action : ∀ h x, MvPolynomial.map (Polynomial.eval₂RingHom (Lifted.coeffMap K A)
    (Fourier.phase ζ h)) (raw x) = MvPolynomial.map
      (Polynomial.eval₂RingHom (Lifted.coeffMap K A) ζ) (raw (perm h x))

namespace LabelTable
variable {K : Type} [Field K] [NumberField K] [Algebra K A]
  {M : ℕ} [NeZero M] {ζ : A} {X : Type} {r D k : ℕ}
  (F : LabelTable K ζ M X r)

def poly : X → Poly A r := fun x =>
  MvPolynomial.map (Polynomial.eval₂RingHom (Lifted.coeffMap K A) ζ) (F.raw x)

abbrev Index (D k : ℕ) := Active (power F.poly k) (k * D)

variable [Finite X]

def sites := insert (0 : Plane) F.layout.finite_supp.toFinset

theorem sites_nonempty : F.sites.Nonempty := Finset.insert_nonempty ..

theorem cover : F.layout.supp ⊆ F.sites := fun _ h =>
  Finset.mem_insert_of_mem (F.layout.finite_supp.mem_toFinset.mpr h)

def orbit (hζ : IsPrimitiveRoot ζ M) (e : F.Index D k) : Fourier.Orbit K ζ M (Fin k → X) where
  layout := F.layout.pow k
  sites := F.sites
  nonempty := F.sites_nonempty
  cover := (F.layout.supp_pow k).trans F.cover
  table := Fourier.substitutedCoeff (M := M) (Lifted.coeffMap K A) ζ F.raw (exponent e.val) k
  nz := by
    intro hz
    apply e.property
    funext x
    simpa only [Fourier.substitutedCoeff,Fourier.phase_one hζ,poly,col,power] using congrFun hz x
  expansion := fun x => (∏ i, F.raw (x i)).coeff (exponent e.val)
  eval := Fourier.substitutedCoeff_eq _ _ _ _ _
  perm := fun h => ⟨(Equiv.refl (Fin k)).arrowCongr (F.perm h),
    fun a _ _ hxy i => F.local_perm h a (hxy i),
    Fourier.substitutedCoeff_perm hζ _ F.raw F.perm F.action _ _ h⟩

theorem orbit_one (hζ : IsPrimitiveRoot ζ M) (e : F.Index D k) :
    (F.orbit hζ e).table 1 = col (power F.poly k) e.val := by
  funext x
  simp only [orbit,Fourier.substitutedCoeff,Fourier.phase_one hζ,col,power,poly]

variable {w : AbsoluteValue A ℝ}

def term (P : FlexPrice Plane w) (z : Fin r → ℝ) (e : F.Index D k) : ℝ :=
  P.real (F.layout.pow k) (col (power F.poly k) e.val) - charge z e.val

theorem term_le (P : FlexPrice Plane w) (z : Fin r → ℝ) (e : F.Index D k) :
    F.term P z e ≤ peak P (F.layout.pow k) (power F.poly k) (k*D) z :=
  le_ciSup (Set.finite_range (fun a : F.Index D k => F.term P z a)).bddAbove e

theorem maximizing (P : FlexPrice Plane w) (z : Fin r → ℝ) (hf : F.poly ≠ 0)
    (hd : Degree F.poly D) (k : ℕ) : ∃ e : F.Index D k,
      F.term P z e = peak P (F.layout.pow k) (power F.poly k) (k*D) z := by
  let _ := active_nonempty (power_ne hf k) (power_degree hd k)
  exact Finite.ciSup_mem (fun e : F.Index D k => F.term P z e)

theorem price_upper {H : ColdPrice K} {Q : ColdPrice A} (hζ : IsPrimitiveRoot ζ M)
    (hq : ExtendsCold H Q) {v : FinPlace K} {D₀ : H.Sample (RingHom.id K) 1 v}
    (R : Lifted D₀ w) {t : ℝ} (ht : 0 < t) {z : Fin r → ℝ} (hf : F.poly ≠ 0)
    (hd : Degree F.poly D) (k : ℕ) :
    score (Temperature.price R.price ht).toFlexPrice F.layout F.poly D k z ≤
      score Q.toFlexPrice F.layout F.poly D k z := by
  obtain ⟨e,he⟩ := F.maximizing (Temperature.price R.price ht).toFlexPrice z hf hd k
  have h := (F.orbit hζ e).upper hζ hq R ht
  rw [F.orbit_one] at h
  unfold score
  rw [← he]
  exact div_le_div_of_nonneg_right ((sub_le_sub h (le_refl (charge z e.val))).trans
    (F.term_le Q.toFlexPrice z e)) (Nat.cast_nonneg k)

end LabelTable
end FLT215

#print axioms FLT215.LabelTable.orbit
#print axioms FLT215.LabelTable.orbit_one
#print axioms FLT215.LabelTable.maximizing
#print axioms FLT215.LabelTable.price_upper
