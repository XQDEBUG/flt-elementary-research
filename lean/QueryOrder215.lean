import RetainedNet215
import Retained215

/-! Corrected queries at a given pair of positions. Permute both degree
indices and leave the assignment and the entire old tensor fixed. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Jet
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Tables.GridFinite Tables.GridFinite.Precision Filter Topology
open scoped Classical

variable {Y V S K : Type} [Field K] {v : AbsoluteValue K ℝ} {hv : IsNonarchimedean v}
  {W : Finset S → ℝ}

structure Request (hv : IsNonarchimedean v) (Y : Type) where
  weight : K
  pos : 0 < v weight
  small : v weight < 1
  signal : Y → integers hv

structure Queries (hv : IsNonarchimedean v) (Y : Type) where
  I : Type
  [finite : Fintype I]
  col : I → Request hv Y

attribute [instance] Queries.finite

namespace Queries
variable (D E : Queries hv Y) (f g : Request hv Y)

def u (i : D.I) := (D.col i).weight
def signal (y : Y) (i : D.I) := (D.col i).signal y

def push : Queries hv Y where
  I := Option D.I
  col := addSlot D.col f

def extend (xs : List (Request hv Y)) : Queries hv Y := xs.foldr (fun r d => d.push r) D

def Same := ∃ e : D.I ≃ E.I, ∀ i, D.col i = E.col (e i)

theorem same_push (h : D.Same E) : (D.push f).Same (E.push f) := by
  obtain ⟨e,he⟩ := h
  refine ⟨e.optionCongr,?_⟩
  rintro (_|i)
  · rfl
  · exact he i

theorem same_swap : ((D.push f).push g).Same ((D.push g).push f) := by
  let flip : Option (Option D.I) → Option (Option D.I)
    | none => some none
    | some none => none
    | some (some i) => some (some i)
  have hi : Function.Involutive flip := by rintro (_|(_|i)) <;> rfl
  exact ⟨⟨flip,flip,hi,hi⟩,by rintro (_|(_|i)) <;> rfl⟩

theorem same_perm {xs ys : List (Request hv Y)} (h : xs.Perm ys) :
    (D.extend xs).Same (D.extend ys) := by
  induction h with
  | nil => exact ⟨Equiv.refl _,fun _ => rfl⟩
  | cons x h ih => exact same_push _ _ x ih
  | swap x y zs => exact same_swap (D.extend zs) x y
  | trans _ _ h₁ h₂ =>
    obtain ⟨e,he⟩ := h₁
    obtain ⟨d,hd⟩ := h₂
    exact ⟨e.trans d,fun i => (he i).trans (hd (e i))⟩

variable [Finite V] [Finite Y] (P : Price W v) (a b : S) (L : Layout S V)
  (T : V → Y → K) (η : integers hv)

def value := total P a b L T D.u η D.signal

theorem value_same (hT : T ≠ 0) (h : D.Same E) :
    D.value P a b L T η = E.value P a b L T η := by
  obtain ⟨e,he⟩ := h
  have lim (F : Queries hv Y) := (uniform_levels P a b L T F.u η F.signal hT
    (fun i => (F.col i).pos) (fun i => (F.col i).small)).1
  refine tendsto_nhds_unique ((lim D).congr' ?_) (lim E)
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [← WithBot.coe_eq_coe (α := ℝ),← level_eq _ _ _ _ _ _ _ _ hT,
    ← level_eq _ _ _ _ _ _ _ _ hT]
  let ren : Cube D.I n ≃ Cube E.I n := Equiv.arrowCongr e (Equiv.refl _)
  let p := (Equiv.refl V).prodCongr (ren.prodCongr ((Equiv.refl Y).prodCongr ren))
  refine P.val_equiv p ?_ ?_
  · intro s z z' h
    exact ⟨h.1,fun h₁ => congrArg ren (h.2.1 h₁),fun h₂ =>
      congrArg ((Equiv.refl Y).prodCongr ren) (h.2.2 h₂)⟩
  · rintro ⟨t,k,y,l⟩
    simp only [array,entry,p,Equiv.prodCongr_apply,Equiv.refl_apply]
    refine congrArg (T t y * ·) (Fintype.prod_equiv e _ _ fun i => ?_)
    simp [u,signal,he,ren]

def deduction := ⨆ n, zeroCost P a b f.weight η.val n

theorem value_push : (D.push f).value P a b L T η =
    expanded P a b L T D.u η D.signal f.weight f.signal := by
  have hu : (D.push f).u = addSlot D.u f.weight := by funext i; cases i <;> rfl
  have hx : (D.push f).signal = fun y => addSlot (D.signal y) (f.signal y) := by
    funext y i; cases i <;> rfl
  rw [value,hu,hx]
  rfl

def readings (hT : T ≠ 0) : Readings (List (Request hv Y)) (Request hv Y) where
  gross xs := (D.extend xs).value P a b L T η
  attach xs r := r :: xs
  zeroCost r := deduction r P a b η
  commute xs r s := value_same _ _ P a b L T η hT (same_swap (D.extend xs) r s)
  nonneg xs r := by
    let E := D.extend xs
    change E.value P a b L T η + deduction r P a b η ≤ (E.push r).value P a b L T η
    rw [value_push]
    exact (le_sub_iff_add_le).mp (net_nonneg P a b L T E.u η E.signal r.weight hT
      (fun i => (E.col i).pos) (fun i => (E.col i).small) r.pos r.small r.signal)

theorem perm_after (hT : T ≠ 0) {xs ys : List (Request hv Y)} (h : xs.Perm ys)
    (zs : List (Request hv Y)) :
    let R := D.readings P a b L T η hT
    R.gross (zs.foldl R.attach xs) = R.gross (zs.foldl R.attach ys) := by
  intro R
  induction zs generalizing xs ys with
  | nil => exact value_same _ _ P a b L T η hT (D.same_perm h)
  | cons r rs ih => exact ih (h.cons r)

end Queries
end FLT215.PowerShear.Jet

#print axioms FLT215.PowerShear.Jet.Queries.same_perm
#print axioms FLT215.PowerShear.Jet.Queries.value_same
#print axioms FLT215.PowerShear.Jet.Queries.value_push
#print axioms FLT215.PowerShear.Jet.Queries.readings
#print axioms FLT215.PowerShear.Jet.Queries.perm_after
