import ResidueBatch215

/-! Finite polynomial output batches on the actual windows. Energy is
computed after the guard correction, including negative formal weights. -/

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

def energy (i : I) := (privateVars i).effective (D.formal i) (w ∘ ι)

def sources := Jet.source F (D.scalar ι (w := w)) (D.readings ι Q B hv hw h)
  (fun i => (D.local_entry ι Q B hv hw i).1) (fun i => (D.local_entry ι Q B hv hw i).2.1)

structure Output (F : SectionData η) where
  u : RatField A r
  pos : 0 < Q.av u
  small : Q.av u < 1
  poly : MvPolynomial I F.B
  degree : Jet.Fits F (D.energy ι (w := w)) (-Real.log (Q.av u)) poly

def emit (op : D.Output ι Q F) :=
  Jet.output F op.u (D.readings ι Q B hv hw h) op.pos op.small op.poly

theorem supplies_output (op : D.Output ι Q F) :
    (D.sources ι Q B hv hw h).Supplies η (D.emit ι Q B hv hw h op) := by
  apply Jet.supplies_eval _ _ _ _ _ _ _ _ _ _ _ _ _ op.degree
  · intro i
    rw [scalar,Q.inclusion_av ι B,multiplier,Window.row_abs _ _ _ hv]
    rfl
  · rw [neg_neg,Real.exp_log op.pos]

def batchNet (xs : List (Jet.Request Q.price.ultra D.all.Inputs)) (R : ℝ) :=
  (D.sources ι Q B hv hw h).net η Q.price a b (S.actual R) (D.seed ι (w := w) d) xs -
    (⨆ n, bill Q.price (fun _ => a) (fun _ => b) (D.scalar ι (w := w)) (fun _ => η.val) n) -
    R * D.all.rate

theorem batch_empty : D.batchNet ι Q B hv hw h S a b [] = D.allNet ι Q B hv hw h S a b := by
  funext R
  unfold batchNet Jet.Queries.net Jet.Queries.charge Jet.Queries.extend
  rw [List.foldr_nil,List.map_nil,List.sum_nil,sub_zero]
  unfold Jet.Queries.value Jet.total Jet.levels allNet
  change (⨆ n, amount Q.price (fun _ => a) (fun _ => b)
    (D.baseSites S R a) (Jet.repeatLabel (I := I) (D.seed ι (w := w) d))
    (D.scalar ι (w := w)) (fun _ => η.val) (D.chosen ι Q B hv hw h) n) - _ - _ = _
  rw [D.repeat_seed]
  rfl

theorem insert_outputs (ops : List (D.Output ι Q F))
    (xs ys : List (Jet.Request Q.price.ultra D.all.Inputs)) :
    D.batchNet ι Q B hv hw h S a b (xs ++ ops.map (D.emit ι Q B hv hw h) ++ ys) =
      D.batchNet ι Q B hv hw h S a b (xs ++ ys) := by
  funext R
  let src := D.sources ι Q B hv hw h
  let out := ops.map (D.emit ι Q B hv hw h)
  have supplied : ∀ q ∈ out, (src.extend []).Supplies η q := by
    intro q hq
    obtain ⟨op,_,rfl⟩ := List.mem_map.mp hq
    exact D.supplies_output ι Q B hv hw h op
  have he := src.net_append η Q.price a b (S.actual R) (D.seed ι (w := w) d)
    (D.seed_ne ι) [] out (xs ++ ys) supplied
  rw [List.append_nil,List.append_nil] at he
  have perm : (xs ++ out ++ ys).Perm (out ++ (xs ++ ys)) := by
    rw [← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  unfold batchNet
  rw [src.net_perm η Q.price a b (S.actual R) _ (D.seed_ne ι) perm,he]

theorem outputs_exact (ops : List (D.Output ι Q F)) :
    D.batchNet ι Q B hv hw h S a b (ops.map (D.emit ι Q B hv hw h)) =
      D.allNet ι Q B hv hw h S a b := by
  simpa only [List.nil_append,List.append_nil,D.batch_empty] using
    D.insert_outputs ι Q B hv hw h S a b ops [] []

end FLT215.Windows

#print axioms FLT215.Windows.supplies_output
#print axioms FLT215.Windows.batch_empty
#print axioms FLT215.Windows.insert_outputs
#print axioms FLT215.Windows.outputs_exact
