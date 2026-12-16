import WindowBody215
import CommonLift215
import LiftTranslation215
import FieldOverlap215

/-! Use one finite precision quotient for all the windows of a draw.
The finite lists contain the factors of the signals, not the row powers. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.GridFinite
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Entry
open scoped Classical

variable {A : Type} [Field A] {v : AbsoluteValue A ℝ} {r s : ℕ}

theorem RationalPrice.inclusion_av (ι : Fin r ↪ Fin s) {P : PlanePrice v} {w : Fin s → ℝ}
    (Q : RationalPrice P w) (B : RationalPrice P (w ∘ ι)) (x : RatField A r) :
    Q.av (inclusion ι A x) = B.av x := by
  by_cases h : x = 0
  · simp [h]
  have h' := (map_ne_zero_iff _ (inclusion ι A).injective).mpr h
  have e := Q.overlap ι B (Layout.atom 0 Unit) (fun _ => x)
  have f := congrArg (fun t : ℝ => (t : WithBot ℝ)) e
  rw [← Q.price.val_eq_real _ (Function.ne_iff.mpr ⟨(),h'⟩),
    ← B.price.val_eq_real _ (Function.ne_iff.mpr ⟨(),h⟩),Function.comp_def,
    Q.price.val_const,B.price.val_const] at f
  exact (expBot_logBot (Q.av.nonneg _)).symm.trans
    ((congrArg expBot f).trans (expBot_logBot (B.av.nonneg _)))

namespace Precision
variable {hv : IsNonarchimedean v} {η : integers hv}

def SectionData.allowed (D : SectionData η) : Subring A :=
  (D.B.comap (reduce η)).map (integers hv).subtype

theorem SectionData.mem (D : SectionData η) {x : integers hv} :
    x.val ∈ D.allowed ↔ reduce η x ∈ D.B := by
  constructor
  · rintro ⟨y,hy,e⟩
    have he : y = x := Subtype.ext e
    exact he ▸ (show reduce η y ∈ D.B from hy)
  · exact fun h => ⟨x,h,rfl⟩

structure Batch (v : AbsoluteValue A ℝ) where
  Id : Type
  [finite : Finite Id]
  value : Id → A
  bound : ∀ i, v (value i) ≤ 1
  valid : ∀ i, Admissible v (value i)

attribute [instance] Batch.finite

namespace Batch
variable {J : Type} [Finite J]

def integral {L : Type} [Field L] (v : AbsoluteValue A ℝ) (hv : IsNonarchimedean v)
    (φ : L →+* A) (x : J → L) (h : ∀ j, IsIntegral ℤ (x j)) : Batch v where
  Id := J
  value := φ ∘ x
  bound j := abv_le_one_of_isIntegral hv (map_isIntegral_int φ (h j))
  valid j := Or.inr (map_isIntegral_int φ (h j)).isAlgebraic

def small (x : J → A) (h : ∀ j, v (x j) < 1 ∨ x j = 1) : Batch v where
  Id := J
  value := x
  bound j := (h j).elim (fun e => e.le) (fun e => by rw [e,map_one])
  valid j := (h j).imp_right fun e => by rw [e]; exact isIntegral_one.isAlgebraic

def join (F : J → Batch v) : Batch v where
  Id := Σ j, (F j).Id
  value i := (F i.1).value i.2
  bound i := (F i.1).bound i.2
  valid i := (F i.1).valid i.2

def Covered (F : Batch v) (D : SectionData η) : Prop := ∀ i, F.value i ∈ D.allowed

theorem together [CharZero A] (η : integers hv) (hη : 0 < v η.val)
    {p : ℕ} (hp : Nat.Prime p) (hs : v p < 1) (F : J → Batch v) :
    ∃ D : SectionData η, ∀ j, (F j).Covered D := by
  let G := join F
  let x (i : G.Id) : integers hv := ⟨G.value i,G.bound i⟩
  obtain ⟨D,hD⟩ := mixed_list η hη hp hs x G.valid
  exact ⟨D,fun j i => D.mem.mpr (hD ⟨j,i⟩)⟩

end Batch
end Precision
end FLT215.Tables.GridFinite

namespace FLT215.Windows
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window Tables.GridFinite.Entry
open Tables.GridFinite.Precision
open scoped Classical NumberField

variable {A : Type} [Field A] {ζ : A} {M : ℕ} [NeZero M] {E : Letters ζ M}
  {K : Type} [Field K] [NumberField K] [Algebra K A]
  {I T : Type} [Fintype I] {W : RearWord} {U : I → Type} [∀ i, Fintype (U i)]
  (D : Windows K E W T U) {v : AbsoluteValue A ℝ} {P : PlanePrice v} [IsAlgClosed A]
  {r : ℕ} (ι : Fin (width I) ↪ Fin r) {w : Fin r → ℝ}
  (Q : RationalPrice P w) (B : RationalPrice P (w ∘ ι)) (hv : v.IsNontrivial)
  (hw : ∀ i : I, (privateVars i).Strict (D.formal i) (w ∘ ι))

def ingredients : Fin 4 → Batch Q.av
  | 0 => Batch.integral _ Q.price.ultra ((inclusion ι A).comp (constants A (width I)))
      (fun z : W.Inputs × I => Lifted.coeffMap K A (D.signal z.1 z.2))
      (fun _ => IsIntegral.map (IsScalarTower.toAlgHom ℤ K A) (D.signal _ _).isIntegral_coe)
  | 1 => Batch.integral _ Q.price.ultra ((inclusion ι A).comp (constants A (width I)))
      (fun i => Lifted.coeffMap K A (D.denom i))
      (fun _ => IsIntegral.map (IsScalarTower.toAlgHom ℤ K A) (D.denom _).isIntegral_coe)
  | 2 => Batch.integral _ Q.price.ultra ((inclusion ι A).comp (constants A (width I))) E.value E.integral
  | 3 => Batch.small (fun z : I × Fin 3 => inclusion ι A (match z.2 with
      | 0 => (privateVars z.1).guard (D.formal z.1) A (w ∘ ι)
      | 1 => (privateVars z.1).baseFactor (D.formal z.1) A (w ∘ ι)
      | 2 => (privateVars z.1).topFactor (D.formal z.1) A (w ∘ ι))) (by
        rintro ⟨i,j⟩
        obtain ⟨_,_,hg,hb,ht⟩ := (privateVars i).factors (D.formal i) B hv (hw i)
        rw [Q.inclusion_av ι B]
        fin_cases j
        · exact hg.imp_right (fun h => by simp only [h,map_one])
        · exact Or.inl hb
        · exact ht.imp_right (fun h => by simp only [h,map_one]))

def batch := Batch.join (D.ingredients ι Q B hv hw)

theorem label_mem {η : integers Q.price.ultra} {F : SectionData η}
    (h : (D.batch ι Q B hv hw).Covered F) (y : D.all.Inputs) (i : I) :
    inclusion ι A (D.liftValue (w ∘ ι) y i) ∈ F.allowed := by
  have hs := h ⟨0,(W.input D.copies y,i)⟩
  have hd := h ⟨1,i⟩
  have hl (a : E.Word) := h ⟨2,a⟩
  have hf (j : Fin 3) := h ⟨3,(i,j)⟩
  simp only [liftValue,entry,map_mul,map_add,map_sum]
  exact F.allowed.add_mem (F.allowed.add_mem (F.allowed.mul_mem (hf 0) hs)
    (F.allowed.mul_mem (F.allowed.mul_mem (hf 2) hd)
      (F.allowed.sum_mem fun j _ => hl (D.upper y i j))))
    (F.allowed.mul_mem (hf 1) (hl (D.base y i)))

end FLT215.Windows

#print axioms FLT215.Tables.GridFinite.RationalPrice.inclusion_av
#print axioms FLT215.Tables.GridFinite.Precision.SectionData.mem
#print axioms FLT215.Tables.GridFinite.Precision.Batch.together
#print axioms FLT215.Windows.ingredients
#print axioms FLT215.Windows.label_mem
