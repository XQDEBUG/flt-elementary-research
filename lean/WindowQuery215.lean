import WindowRing215

/-! At a fixed positive temperature all occurrences use the same lifts.
Compare the actual raw rows to the resulting corrected columns before
any limit in the distance to the rear. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window Tables.GridFinite.Entry
open Tables.GridFinite.Precision PowerShear
open scoped Classical NumberField

namespace FixedPlaces
variable {K : Subfield ℂ} [NumberField K] {H : ColdPrice K}
  {A : Type} [Field A] [Algebra K A] [IsGalois K A] [IsAlgClosed A]
  (C : FixedPlaces H A) {s : Finset (FinPlace K)} (p : C.Draw s) (a : s)
  {t : ℝ} (ht : 0 < t) {r : ℕ} (w : Fin r → ℝ)
  {M : ℕ} [NeZero M] {ζ : A} {E : Letters ζ M} {ρ : A →+* ℂ}
  {d : ℕ} {J : Type} [Finite J] (R : J → Occurrence K E ρ d)

theorem one_section (η : integers (C.arena p a ht w).price.ultra)
    (hη : 0 < (C.arena p a ht w).av η.val)
    (ι : ∀ j, Fin (width (R j).I) ↪ Fin r)
    (hw : ∀ j i, (privateVars i).Strict ((R j).D.formal i) (w ∘ ι j))
    (extra : Batch (C.arena p a ht w).av) :
    ∃ F : SectionData η, extra.Covered F ∧ ∀ j,
      ((R j).D.batch (ι j) (C.arena p a ht w) (C.arena p a ht (w ∘ ι j))
        (C.thermal_nontrivial p a ht) (hw j)).Covered F := by
  let _ : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  let _ : CharZero (RatField A r) := charZero_of_injective_ringHom (constants A r).injective
  let G (j : J) := (R j).D.batch (ι j) (C.arena p a ht w) (C.arena p a ht (w ∘ ι j))
    (C.thermal_nontrivial p a ht) (hw j)
  obtain ⟨F,hF⟩ := Batch.together η hη a.val.resPrime.property (C.arena_prime p a ht w)
    (fun j : Option J => j.elim extra G)
  exact ⟨F,hF none,fun j => hF (some j)⟩

end FixedPlaces

namespace Windows
variable {A : Type} [Field A] {ζ : A} {M : ℕ} [NeZero M] {E : Letters ζ M}
  {K : Type} [Field K] [NumberField K] [Algebra K A]
  {I T : Type} [Fintype I] {W : RearWord} {U : I → Type} [∀ i, Fintype (U i)]
  (D : Windows K E W T U) {v : AbsoluteValue A ℝ} {P : PlanePrice v} [IsAlgClosed A]
  {r : ℕ} (ι : Fin (width I) ↪ Fin r) {w : Fin r → ℝ}
  (Q : RationalPrice P w) (B : RationalPrice P (w ∘ ι)) (hv : v.IsNontrivial)
  (hw : ∀ i : I, (privateVars i).Strict (D.formal i) (w ∘ ι))
  {η : integers Q.price.ultra} {F : SectionData η}
  (h : (D.batch ι Q B hv hw).Covered F)

def scalar (i : I) := inclusion ι A (D.multiplier (w ∘ ι) i)

def rawEntry (i : I) (y : D.all.Inputs) := inclusion ι A (D.liftValue (w ∘ ι) y i)

include B hv hw in
theorem local_entry (i : I) :
    0 < Q.av (D.scalar ι (w := w) i) ∧ Q.av (D.scalar ι (w := w) i) < 1 ∧
    ∀ y, Q.av (D.rawEntry ι (w := w) i y) ≤ 1 := by
  simp only [scalar,rawEntry,Q.inclusion_av ι B]
  exact D.local_data _ B hv hw i

def localLift (i : I) (y : D.all.Inputs) : integers Q.price.ultra :=
  ⟨D.rawEntry ι (w := w) i y,(D.local_entry ι Q B hv hw i).2.2 y⟩

def residue (i : I) (y : D.all.Inputs) : F.B :=
  ⟨reduce η (D.localLift ι Q B hv hw i y), F.mem.mp (D.label_mem ι Q B hv hw h y i)⟩

def chosen (i : I) (y : D.all.Inputs) := (F.lift (D.residue ι Q B hv hw h i y)).val

variable {V : Type} [Finite V] (a b : Plane) (L : Layout Plane V)
  (T₀ : V → D.all.Inputs → RatField A r)

theorem change_lift (i : I) :
    gross Q.price a b L T₀ (D.scalar ι (w := w) i) η.val (D.chosen ι Q B hv hw h i) =
      gross Q.price a b L T₀ (D.scalar ι (w := w) i) η.val (D.rawEntry ι (w := w) i) :=
  quotient_lift Q.price a b L T₀ _ (integers Q.price.ultra).subtype (fun x => x.property) η
    (F.lift ∘ D.residue ι Q B hv hw h i) (D.localLift ι Q B hv hw i) (fun _ => F.right _)

-- Use the same finite-pair convention as the arbitrary-site bounds.
local instance : DecidableEq Plane := fun _ _ => Classical.propDecidable _

theorem compare_row (i : I) (hT : T₀ ≠ 0) (hη : 0 < Q.av η.val) (old : ℝ) (k : ℕ) :
    let u := D.scalar ι (w := w) i
    let Δ := gross Q.price a b L T₀ u 0 (D.rawEntry ι (w := w) i) k - old
    let c := (⨆ n, gross Q.price a b L T₀ u η.val (D.chosen ι Q B hv hw h i) n) - old -
      (⨆ n, zeroCost Q.price a b u η.val n)
    Δ - geometric (Flat.width {a,b}) (Q.av (u * η.val)) ≤ c ∧
      c ≤ Δ + geometric (Flat.width {a,b}) (Q.av u ^ (k+1)) := by
  dsimp only
  rw [D.change_lift ι Q B hv hw h a b L T₀ i]
  obtain ⟨hu,hs,_⟩ := D.local_entry ι Q B hv hw i
  let φ := (integers Q.price.ultra).subtype
  have bd (x : integers Q.price.ultra) : Q.av (φ x) ≤ 1 := x.property
  have z := retained_comparison Q.price a b L T₀ φ bd hu hs η (D.localLift ι Q B hv hw i) hT hη old
  have t := (gross_limit Q.price a b L T₀ φ bd hu hs 0 (D.localLift ι Q B hv hw i) hT).2 k
  rw [map_zero] at t
  exact ⟨(sub_le_sub (sub_le_sub (sub_nonneg.mp t.1) le_rfl) le_rfl).trans z.1,
    z.2.trans (by rw [sub_add_eq_add_sub]; exact sub_le_sub (sub_le_iff_le_add'.mp t.2) le_rfl)⟩

end Windows
end FLT215

#print axioms FLT215.FixedPlaces.one_section
#print axioms FLT215.Windows.local_entry
#print axioms FLT215.Windows.residue
#print axioms FLT215.Windows.change_lift
#print axioms FLT215.Windows.compare_row
