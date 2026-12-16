import JointPrecision215
import RectangleComparison215

/-! The whole window product with one common floor and target. A single
copy of the assignment is retained at the floor, including when the
list of rows is empty. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Windows
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window Tables.GridFinite.Entry
open Tables.GridFinite.Precision PowerShear PowerShear.Rectangle
open scoped Classical NumberField

variable {A : Type} [Field A] {ζ : A} {M : ℕ} [NeZero M] {E : Letters ζ M}
  {K : Type} [Field K] [NumberField K] [Algebra K A]
  {I T : Type} [Fintype I] {W : RearWord} {U : I → Type} [∀ i, Fintype (U i)]
  (D : Windows K E W T U) {v : AbsoluteValue A ℝ} {P : PlanePrice v}
  {r : ℕ} (ι : Fin (width I) ↪ Fin r) {w : Fin r → ℝ}
  (Q : RationalPrice P w) (B : RationalPrice P (w ∘ ι))
  {d : ℕ} {O J : Type} [Fintype O] [Fintype J]
  (S : LabelAction.Sites (D.action d) O J) (R : ℝ) (a b : Plane)

abbrev Raised (d : ℕ) := D.Format d × D.all.Inputs
abbrev Slots (d : ℕ) := Rows (fun _ : I => D.all.Inputs) (fun _ => d)

def full (d : ℕ) := inclusion ι A ∘ D.body (w ∘ ι) d

def seeded (d : ℕ) (z : D.Raised d) (y : I → D.all.Inputs) : RatField A r :=
  if (∀ i, y i = z.2) ∧ z.2 = D.inputAt d z.1 then D.full ι (w := w) d (z.1.1,z.1.2.1,0) else 0

theorem seeded_ne : D.seeded ι (w := w) d ≠ 0 := by
  let y : D.all.Inputs := Classical.arbitrary _
  let z : D.Format d := (D.all.copiesOf y,(D.action d).old y,0)
  intro he
  have h := congrFun (congrFun he (z,y)) (fun _ => y)
  simp [seeded,inputAt,z,full,body,copies_eq_one,read_copies,powers] at h

def merge (d : ℕ) (z : D.Raised d × D.Slots d) : D.Raised d :=
  ((z.1.1.1,z.1.1.2.1,fun i => (z.2 i).1),z.1.2)

def splitRows (d : ℕ) (z : D.Raised d) : D.Raised d × D.Slots d :=
  (z,fun i => (z.1.2.2 i,z.2,0))

def live (d : ℕ) (z : D.Raised d × D.Slots d) : Prop :=
  ∀ i, (z.2 i).2 = (z.1.2,0)

theorem full_entry (z : D.Format d) :
    D.full ι (w := w) d z = D.full ι (w := w) d (z.1,z.2.1,0) *
      ∏ i, (D.scalar ι (w := w) i * D.rawEntry ι (w := w) i (D.inputAt d z)) ^ (z.2.2 i).val := by
  have hz : D.powers (w ∘ ι) (D.inputAt d z) (0 : Row I d) = 1 := by simp [powers]
  have step {L : Type} [Field L] (p : Prop) [Decidable p] (x : L) :
      (if p then (1 : L) else 0) * x = if p then x else 0 := by by_cases h : p <;> simp [h]
  unfold inputAt at hz
  simp only [full,Function.comp_apply,body,scalar,rawEntry,inputAt,hz,← map_mul,← map_pow,
    ← map_prod,mul_assoc]
  exact congrArg (inclusion ι A) (congrArg (fun x => constants A (width I) (D.all.table A z.1) * x)
    (step (z.2.1 = (D.action d).old (D.all.read (D.action d).origin z.1)) _).symm)

theorem raw_rectangle (z : D.Raised d × D.Slots d) :
    Rectangle.table (D.seeded ι (w := w) d) (D.scalar ι (w := w)) 0 (D.rawEntry ι (w := w))
      (fun _ => d) z = FloorCopy.tagged (D.full ι (w := w) d) (D.inputAt d) (D.merge d z) *
        (if D.live d z then 1 else 0) := by
  by_cases h : D.live d z
  · have h₁ (i) : (z.2 i).2.1 = z.1.2 := congrArg Prod.fst (h i)
    have h₂ (i) : (z.2 i).2.2 = 0 := congrArg Prod.snd (h i)
    rw [ite_eq_left h,mul_one]
    have eq := D.full_entry ι (w := w) (D.merge d z).1
    unfold FloorCopy.tagged
    rw [eq]
    have hread : D.inputAt d (D.merge d z).1 = D.inputAt d z.1.1 := rfl
    have hlabel : (D.merge d z).2 = z.1.2 := rfl
    rw [hread,hlabel]
    by_cases he : z.1.2 = D.inputAt d z.1.1
    · rw [ite_eq_left he,Rectangle.table,seeded,ite_eq_left (And.intro h₁ he)]
      simp only [h₁,h₂,he,Pi.zero_apply,row_raw,Fin.val_zero,eq_self,ite_true]
      rfl
    · rw [ite_eq_right he]
      simp only [Rectangle.table,seeded,he,and_false,ite_false,zero_mul]
  · rw [ite_eq_right h,mul_zero,Rectangle.table]
    by_cases he : ∀ i, (z.2 i).2.1 = z.1.2
    · have hn : ∃ i, (z.2 i).2.2 ≠ 0 := by
        by_contra! hz
        exact h (fun i => Prod.ext (he i) (hz i))
      obtain ⟨i,hi⟩ := hn
      apply mul_eq_zero_of_right
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [row_raw,Fin.val_eq_zero_iff,hi])
    · simp [seeded,he]

variable [Finite T]

def baseSites := (S.actual R).prod (Layout.atom a D.all.Inputs)

theorem raw_amount (hb : S.rows.map S.rowsAt = Layout.atom b (Row I d)) :
    amount Q.price (fun _ => a) (fun _ => b) (D.baseSites S R a) (D.seeded ι (w := w) d)
      (D.scalar ι (w := w)) 0 (D.rawEntry ι (w := w)) (fun _ => d) =
      Q.price.real (D.baseSites S R a) (FloorCopy.tagged (D.full ι (w := w) d) (D.inputAt d)) := by
  let N := D.baseSites S R a
  let M := N.prod (sites (fun _ => a) (fun _ => b) (fun _ : I => D.all.Inputs) (fun _ => d))
  have hm : M.Local N (D.merge d) := by
    unfold M N baseSites LabelAction.Sites.actual
    rw [hb]
    intro p x y h
    exact ⟨⟨h.1.1.1,h.1.1.2.1,fun e => funext fun i => (h.2 i).1 e⟩,h.1.2⟩
  have hs : N.Local M (D.splitRows d) := by
    unfold M N baseSites LabelAction.Sites.actual
    rw [hb]
    intro p x y h
    exact ⟨h,fun i => ⟨fun e => congrFun (h.1.2.2 e) i,fun e => Prod.ext (h.2 e) rfl⟩⟩
  unfold amount FlexPrice.real
  apply congrArg (fun x : WithBot ℝ => x.unbotD 0)
  apply le_antisymm
  · refine Q.price.val_le_of_pull_mul hm (g := fun z => if D.live d z then 1 else 0) ?_ ?_
      (D.raw_rectangle ι)
    · apply Layout.At.pure (s := a)
      intro x y h
      have e : D.live d x ↔ D.live d y := forall_congr' fun i => by
        rw [(h.2 i).2 rfl,h.1.2 rfl]
      simp only [e]
    · intro z; split <;> simp
  · refine Q.price.val_le_of_pull hs ?_
    intro z
    rw [D.raw_rectangle ι,ite_eq_left (show D.live d (D.splitRows d z) from fun _ => rfl),mul_one]
    rfl

include B in
theorem peel_all [IsAlgClosed A] (ha : D.Reaches S R a)
    (hb : S.rows.map S.rowsAt = Layout.atom b (Row I d)) :
    amount Q.price (fun _ => a) (fun _ => b) (D.baseSites S R a) (D.seeded ι (w := w) d)
      (D.scalar ι (w := w)) 0 (D.rawEntry ι (w := w)) (fun _ => d) - R * D.all.rate =
      (D.test d S.positions).path.net P d (w ∘ ι) R := by
  have e := FloorCopy.copy_all Q.price (S.actual R) (D.full ι (w := w) d) (D.inputAt d)
    (a := a) (fun j => convexHull_mono (s := Set.range (fun k => S.anchor j k + R • D.all.position j k))
      (by
        rintro _ ⟨k,rfl⟩
        refine ⟨fun z => z.1 j k,fun _ _ h => h.1 j k rfl,?_⟩
        intro z hz
        have hn : D.all.table A z.1 ≠ 0 := fun he => hz (by simp [full,body,he])
        exact congrArg (fun y : D.all.Space => y j k)
          (D.all.copies_of_nonzero (D.action d).origin z.1 hn)) (ha j))
  rw [D.raw_amount ι Q S R a b hb]
  have eq := congrArg (fun x : WithBot ℝ => x.unbotD 0) e
  exact (congrArg (· - R * D.all.rate) (eq.trans (Q.overlap ι B _ _))).trans
    (D.actual_net _ B d S R)

end FLT215.Windows

#print axioms FLT215.Windows.seeded_ne
#print axioms FLT215.Windows.full_entry
#print axioms FLT215.Windows.raw_rectangle
#print axioms FLT215.Windows.raw_amount
#print axioms FLT215.Windows.peel_all
