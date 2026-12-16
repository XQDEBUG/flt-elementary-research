import WindowQuery215
import FloorRows215

/-! Extract one factor from the polynomial body. The other rows, old
records, origins and rear copies keep their actual sites. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Windows
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window Tables.GridFinite.Entry
open Tables.GridFinite.Precision PowerShear
open scoped Classical NumberField

variable {A : Type} [Field A] {ζ : A} {M : ℕ} [NeZero M] {E : Letters ζ M}
  {K : Type} [Field K] [NumberField K] [Algebra K A]
  {I T : Type} [Fintype I] {W : RearWord} {U : I → Type} [∀ i, Fintype (U i)]
  (D : Windows K E W T U) {v : AbsoluteValue A ℝ} {P : PlanePrice v}
  {r : ℕ} (ι : Fin (width I) ↪ Fin r) {w : Fin r → ℝ}
  (Q : RationalPrice P w) (B : RationalPrice P (w ∘ ι))
  {d : ℕ} {O J : Type} [Fintype O] [Fintype J]
  (S : LabelAction.Sites (D.action d) O J) (R : ℝ) (i : I)

abbrev Format (d : ℕ) := D.all.Space × T × Row I d

def inputAt (d : ℕ) (z : D.Format d) := D.all.read (D.action d).origin z.1

def frozen (d : ℕ) (z : D.Format d) : D.Format d :=
  (z.1,z.2.1,Function.update z.2.2 i 0)

def rest (d : ℕ) (z : D.Format d) := inclusion ι A (D.body (w ∘ ι) d (D.frozen i d z))

def put (d : ℕ) (z : D.Format d × Idx d) : D.Format d :=
  (z.1.1,z.1.2.1,Function.update z.1.2.2 i z.2)

theorem powers_update (z : Row I d) (y : D.all.Inputs) (k : Idx d) :
    D.powers (w ∘ ι) y (Function.update z i k) =
      D.powers (w ∘ ι) y (Function.update z i 0) *
        (D.multiplier (w ∘ ι) i * D.liftValue (w ∘ ι) y i)^k.val := by
  let f (l : Idx d) (j : I) := (D.multiplier (w ∘ ι) j * D.liftValue (w ∘ ι) y j) ^
    (Function.update z i l j).val
  change (∏ j, f k j) = (∏ j, f 0 j) * _
  rw [← Finset.prod_erase_mul _ (f k) (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (f 0) (Finset.mem_univ i)]
  have e : (∏ j ∈ Finset.univ.erase i, f k j) = ∏ j ∈ Finset.univ.erase i, f 0 j := by
    exact Finset.prod_congr rfl fun j hj => by simp only [f,Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [e]
  simp [f]

private theorem condition_mul {L : Type} [Field L] (p : Prop) [Decidable p] (x y : L) :
    (if p then x else 0) * y = if p then x*y else 0 := by
  by_cases h : p <;> simp [h]

theorem recover_entry (z : D.Format d × Idx d) :
    FloorCopy.raw (D.rest ι (w := w) i d) (D.inputAt d)
      (D.scalar ι (w := w) i) (D.rawEntry ι (w := w) i) d z =
      inclusion ι A (D.body (w ∘ ι) d (D.put i d z)) := by
  simp only [FloorCopy.raw,rest,inputAt,scalar,rawEntry,body,frozen,put]
  rw [D.powers_update ι i (k := z.2)]
  simp only [← map_mul,← map_pow,mul_assoc]
  exact congrArg (inclusion ι A) (congrArg (fun x => constants A (width I) (D.all.table A z.1.1) * x)
    (condition_mul (z.1.2.1 = (D.action d).old (D.all.read (D.action d).origin z.1.1)) _ _))

theorem rest_nz : D.rest ι (w := w) i d ≠ 0 := by
  let y : D.all.Inputs := Classical.arbitrary _
  let z : D.Format d := (D.all.copiesOf y,(D.action d).old y,0)
  have he : D.frozen i d z = z := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext j
    by_cases h : j = i <;> simp [frozen,z,h]
  refine Function.ne_iff.mpr ⟨z,?_⟩
  rw [rest,he]
  simp [body,z,copies_eq_one,read_copies,powers]

theorem rest_support (z : D.Format d) (h : D.rest ι (w := w) i d z ≠ 0) :
    D.all.table (RatField A r) z.1 ≠ 0 := by
  intro hn
  have he : D.all.table A z.1 = 0 := by
    by_contra hc
    have e := D.all.copies_of_nonzero (D.action d).origin _ hc
    exact one_ne_zero ((D.all.copies_eq_one (A := RatField A r) _).symm.trans
      ((congrArg (D.all.table (RatField A r)) e).trans hn))
  exact h (by simp [rest,body,frozen,he])

variable [Finite T] (a b : Plane)

theorem recover_price (hb : S.rows.map S.rowsAt = Layout.atom b (Row I d)) :
    Q.price.real ((S.actual R).prod (Layout.atom b (Idx d)))
      (FloorCopy.raw (D.rest ι (w := w) i d) (D.inputAt d) (D.scalar ι (w := w) i)
        (D.rawEntry ι (w := w) i) d) =
      Q.price.real (S.actual R) (inclusion ι A ∘ D.body (w ∘ ι) d) := by
  let N := S.actual R
  have hp : (N.prod (Layout.atom b (Idx d))).Local N (D.put i d) := by
    unfold N LabelAction.Sites.actual
    rw [hb]
    intro p x y h
    refine ⟨h.1.1,h.1.2.1,fun e => ?_⟩
    dsimp only [put]
    rw [h.1.2.2 e,h.2 e]
  let take (z : D.Format d) : D.Format d × Idx d := (z,z.2.2 i)
  have ht : N.Local (N.prod (Layout.atom b (Idx d))) take := by
    unfold N LabelAction.Sites.actual
    rw [hb]
    intro p x y h
    exact ⟨h,fun e => congrFun (h.2.2 e) i⟩
  unfold FlexPrice.real
  apply congrArg (fun x : WithBot ℝ => x.unbotD 0)
  apply le_antisymm
  · exact Q.price.val_le_of_pull hp (D.recover_entry ι i)
  · refine Q.price.val_le_of_pull ht ?_
    intro z
    rw [D.recover_entry ι i]
    simp [put,take]

def atFloor (d : ℕ) := Function.curry (FloorCopy.tagged (D.rest ι (w := w) i d) (D.inputAt d))

def Reaches (a : Plane) := ∀ j, a ∈ convexHull ℝ
  (Set.range (fun k => S.anchor j k + R • D.all.position j k))

def rearVertices (j : D.all.blocks) : Set Plane :=
  {x | ∃ k, S.anchor j k = 0 ∧ D.all.position j k = x}

theorem reaches_vertical (e : Plane) (s c : ℝ) (hr : s ≤ R*c)
    (front : ∀ j, ∃ t : ℝ, -s ≤ t ∧ S.anchor j ((D.action d).origin j) = t • e)
    (back : ∀ j, (-c) • e ∈ convexHull ℝ (D.rearVertices S j)) :
    D.Reaches S R ((-s) • e) := by
  intro j
  let A := Set.range (fun k => S.anchor j k + R • D.all.position j k)
  obtain ⟨t,ht,hj⟩ := front j
  have hf : t • e ∈ A := ⟨(D.action d).origin j,by simp only [(D.action d).origin_zero,hj,smul_zero,add_zero]⟩
  have hsub : D.rearVertices S j ⊆ {x | R • x ∈ convexHull ℝ A} := by
    rintro _ ⟨k,hk,rfl⟩
    exact subset_convexHull ℝ A ⟨k,by simp only [hk,zero_add]⟩
  have hc : Convex ℝ {x | R • x ∈ convexHull ℝ A} := by
    intro x hx y hy u v hu hv huv
    change R • (u • x + v • y) ∈ convexHull ℝ A
    rw [smul_add,smul_comm R u,smul_comm R v]
    exact convex_convexHull ℝ A hx hy hu hv huv
  have hrear : R • ((-c) • e) ∈ convexHull ℝ A := convexHull_min hsub hc (back j)
  rw [smul_smul,mul_neg] at hrear
  have h := FloorCopy.vertical e (-s) t (-(R*c)) ht (neg_le_neg hr) (convexHull ℝ A)
    (subset_convexHull ℝ A hf) hrear
  exact convexHull_min (Set.Subset.refl _) (convex_convexHull ℝ A) h

variable [IsAlgClosed A]

include B in
theorem peel (ha : D.Reaches S R a) (hb : S.rows.map S.rowsAt = Layout.atom b (Row I d)) :
    gross Q.price a b (S.actual R) (D.atFloor ι (w := w) i d) (D.scalar ι (w := w) i) 0
      (D.rawEntry ι (w := w) i) d - R * D.all.rate =
      (D.test d S.positions).path.net P d (w ∘ ι) R := by
  have h := FloorCopy.recorded_raw Q.price a b (S.actual R) (D.rest ι (w := w) i d)
    (D.scalar ι (w := w) i) d D.all (D.action d).origin Prod.fst
    (fun j k => S.anchor j k + R • D.all.position j k) (fun j k _ _ e => e.1 j k rfl)
    (D.rest_support ι i) ha (D.rawEntry ι (w := w) i)
  exact (congrArg (· - R * D.all.rate) (h.trans ((D.recover_price ι Q S R i b hb).trans
    (Q.overlap ι B _ _)))).trans (D.actual_net _ B d S R)

end FLT215.Windows

#print axioms FLT215.Windows.powers_update
#print axioms FLT215.Windows.recover_entry
#print axioms FLT215.Windows.rest_nz
#print axioms FLT215.Windows.rest_support
#print axioms FLT215.Windows.recover_price
#print axioms FLT215.Windows.reaches_vertical
#print axioms FLT215.Windows.peel
