import ArenaPrice215
import OAI.NumberTheory.Beal.LocalModel.Construction

/-! A surjective value group above each prescribed sample. The same local
model works for every finite chart and every table at that temperature. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.GridFinite.Union
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open Entry Precision Filter Topology
open scoped Classical

abbrev Address := ℝ × ℕ
abbrev Ambient (A : Type) [Field A] := FieldOf Address A

variable {A : Type} [Field A] {v : AbsoluteValue A ℝ} {P : PlanePrice v} {r : ℕ}

def names (w : Fin r → ℝ) : Fin r ↪ Address :=
  ⟨fun i => (w i,i.val),fun _ _ h => Fin.ext (congrArg Prod.snd h)⟩

def base (A : Type) [Field A] : A →+* Ambient A :=
  (algebraMap (MvPolynomial Address A) (Ambient A)).comp MvPolynomial.C

theorem embed_constants (j : Fin r ↪ Address) (x : A) :
    embed A j (constants A r x) = base A x := by
  rw [constants,RingHom.comp_apply,embed_poly,MvPolynomial.rename_C]
  rfl

namespace Extension
variable [IsAlgClosed A] (G : Extension P (Prod.fst : Address → ℝ)) (hv : v.IsNontrivial)

def toPrice : PriceAt (Ambient A) where
  av := G.av
  price := G.price
  onto := G.onto hv (fun x => ⟨(x,0),rfl⟩)

include hv in
theorem base_av (x : A) : G.av (base A x) = v x := by
  let j := names (fun _ : Fin 0 => (0 : ℝ))
  obtain ⟨Q⟩ := rational_price P hv (Prod.fst ∘ j)
  rw [← embed_constants j,G.scalar j Q,Q.old_av]

include hv in
theorem base_table {X : Type} [Finite X] (L : Layout Plane X) (T : X → A) :
    G.price.real L (base A ∘ T) = P.real L T := by
  let j := names (fun _ : Fin 0 => (0 : ℝ))
  obtain ⟨Q⟩ := rational_price P hv (Prod.fst ∘ j)
  rw [← Q.old L T,← G.table j Q]
  simp only [Function.comp_def,embed_constants]

variable [CharZero A] (p : Nat.Primes) (hp : v p.val < 1)

theorem hasQbar : Nonempty (AlgebraicClosure ℚ →+* Ambient A) :=
  ⟨(base A).comp ((IsAlgClosed.lift (R := ℚ) : AlgebraicClosure ℚ →ₐ[ℚ] A).toRingHom)⟩

include hv hp in
theorem prime_small : G.av (p.val : Ambient A) < 1 := by
  rw [← map_natCast (base A),G.base_av hv]
  exact hp

variable [CharZero (Ambient A)]

private theorem algebraic_image {F B : Type} [Field F] [Field B] [CharZero B]
    (f : F →+* B) {x : F} (h : IsAlgebraic ℤ x) : IsAlgebraic ℚ (f x) :=
  h.ringHom_of_comp_eq (algebraMap ℤ ℚ) f (algebraMap ℤ ℚ).injective_int
    (Subsingleton.elim _ _)

def lab (keep : Finset (Ambient A)) : LocalModel (Ambient A) p :=
  LocalModel.make p (G.toPrice hv) (G.prime_small hv p hp) hasQbar keep

theorem lab_chart (keep : Finset (Ambient A)) (w : Fin r → ℝ) (Q : RationalPrice P w)
    {X : Type} [Finite X] (L : Layout Plane X) (T : X → RatField A r) :
    (G.lab hv p hp keep).price.real L (embed A (names w) ∘ T) = Q.price.real L T :=
  G.table (names w) Q L T

theorem lab_scalar (keep : Finset (Ambient A)) (w : Fin r → ℝ) (Q : RationalPrice P w)
    (x : RatField A r) : (G.lab hv p hp keep).av (embed A (names w) x) = Q.av x :=
  G.scalar (names w) Q x

theorem lab_contains (keep : Finset (Ambient A)) (w : Fin r → ℝ) (Q : RationalPrice P w)
    (B : Batch Q.av) (hk : ∀ i, embed A (names w) (B.value i) ∈ keep) :
    ∀ i z, embed A (names w) (B.value i) ∈ (G.lab hv p hp keep).S z := by
  intro i z
  let L := G.lab hv p hp keep
  have ho : embed A (names w) (B.value i) ∈ L.O := by
    rcases B.valid i with h|h
    · exact L.mem_O_of_lt ((G.lab_scalar hv p hp keep w Q _).trans_lt h)
    apply L.mem_O_of_alg ((G.lab_scalar hv p hp keep w Q _).trans_le (B.bound i))
    exact algebraic_image (embed A (names w)) h
  exact LocalModel.mem_make (P := G.toPrice hv) (hp := G.prime_small hv p hp)
    (halg := hasQbar) (hk i) ho z

end Extension
end FLT215.Tables.GridFinite.Union

#print axioms FLT215.Tables.GridFinite.Union.Extension.base_av
#print axioms FLT215.Tables.GridFinite.Union.Extension.base_table
#print axioms FLT215.Tables.GridFinite.Union.Extension.lab
#print axioms FLT215.Tables.GridFinite.Union.Extension.lab_chart
#print axioms FLT215.Tables.GridFinite.Union.Extension.lab_scalar
#print axioms FLT215.Tables.GridFinite.Union.Extension.lab_contains
