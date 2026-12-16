import RetainedOutput215
import WindowLedger215

/-! Apply the polynomial output rule to the same finite precision ring,
floor labels and coefficient tensor used in the joint window comparison. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Windows
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window Tables.GridFinite.Entry
open Tables.GridFinite.Precision PowerShear PowerShear.Rectangle Filter Topology
open scoped Classical NumberField

variable {A : Type} [Field A] {ζ : A} {M : ℕ} [NeZero M] {E : Letters ζ M}
  {K : Type} [Field K] [NumberField K] [Algebra K A]
  {I T : Type} [Fintype I] [Finite T] {W : RearWord} {U : I → Type} [∀ i, Fintype (U i)]
  (D : Windows K E W T U) {v : AbsoluteValue A ℝ} {P : PlanePrice v} [IsAlgClosed A]
  {r : ℕ} (ι : Fin (width I) ↪ Fin r) {w : Fin r → ℝ}
  (Q : RationalPrice P w) (B : RationalPrice P (w ∘ ι)) (hv : v.IsNontrivial)
  (hw : ∀ i : I, (privateVars i).Strict (D.formal i) (w ∘ ι))
  {η : integers Q.price.ultra} {F : SectionData η}
  (h : (D.batch ι Q B hv hw).Covered F)
  {d : ℕ} {O J : Type} [Fintype O] [Fintype J]
  (S : LabelAction.Sites (D.action d) O J) (a b : Plane)

def seed (d : ℕ) (z : D.Format d) (y : D.all.Inputs) :=
  if y = D.inputAt d z then D.full ι (w := w) d (z.1,z.2.1,0) else 0

theorem repeat_seed : Jet.repeatLabel (I := I) (D.seed ι (w := w) d) =
    D.seeded ι (w := w) d := by
  funext z y
  by_cases he : ∀ i, y i = z.2 <;> simp only [Jet.repeatLabel,seed,seeded,he,
    implies_true,true_and,false_and,ite_true,ite_false]

theorem seed_ne : D.seed ι (w := w) d ≠ 0 := by
  intro he
  apply D.seeded_ne ι (w := w) (d := d)
  rw [← D.repeat_seed,he]
  funext z y
  simp [Jet.repeatLabel]

def readings (y : D.all.Inputs) (i : I) := D.residue ι Q B hv hw h i y

def outputNet (u : RatField A r) (q : D.all.Inputs → F.B) (R : ℝ) :=
  Jet.expanded Q.price a b (S.actual R) (D.seed ι (w := w) d) (D.scalar ι (w := w)) η
    (fun y i => F.lift (D.readings ι Q B hv hw h y i)) u (F.lift ∘ q) -
    (⨆ n, zeroCost Q.price a b u η.val n) -
    (⨆ n, bill Q.price (fun _ => a) (fun _ => b) (D.scalar ι (w := w)) (fun _ => η.val) n) -
    R * D.all.rate

theorem output_free (u : RatField A r) (hu : 0 < Q.av u) (hu' : Q.av u < 1)
    (q : D.all.Inputs → F.B) (f : MvPolynomial I (integers Q.price.ultra))
    (hf : Jet.Weighted Q.price.ultra (D.scalar ι (w := w)) u f)
    (hq : ∀ y, MvPolynomial.eval₂Hom (reduce η)
      (fun i => (D.readings ι Q B hv hw h y i).val) f = (q y).val) :
    D.outputNet ι Q B hv hw h S a b u q = D.allNet ι Q B hv hw h S a b := by
  funext R
  have he := Jet.residue_output Q.price a b (S.actual R) (D.seed ι (w := w) d)
    (D.scalar ι (w := w)) η (D.seed_ne ι) (fun i => (D.local_entry ι Q B hv hw i).1)
    (fun i => (D.local_entry ι Q B hv hw i).2.1) u hu hu' F (D.readings ι Q B hv hw h) q f hf hq
  dsimp only at he
  rw [sub_right_comm,sub_eq_zero] at he
  unfold outputNet allNet
  rw [he]
  unfold Jet.total Jet.levels
  rw [D.repeat_seed]
  rfl

end FLT215.Windows

#print axioms FLT215.Windows.repeat_seed
#print axioms FLT215.Windows.seed_ne
#print axioms FLT215.Windows.output_free
