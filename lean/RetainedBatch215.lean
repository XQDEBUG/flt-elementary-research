import QueryOrder215

/-! A polynomial expression on the original columns survives arbitrary
later extensions. No new precision ring or independent inputs are needed. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Jet
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Tables.GridFinite Tables.GridFinite.Precision MvPolynomial
open scoped Classical

variable {I Y V S K : Type} [Field K] {v : AbsoluteValue K ℝ} {hv : IsNonarchimedean v}
  {W : Finset S → ℝ}

theorem Weighted.push [Fintype I] {u : I → K} {w : K} {f : MvPolynomial I (integers hv)}
    (hf : Weighted hv u w f) (z : K) : Weighted hv (addSlot u z) w (rename some f) := by
  intro m hm
  obtain ⟨k,rfl,hk⟩ := coeff_rename_ne_zero some f m (mem_support_iff.mp hm)
  have hi : Function.Injective (some : I → Option I) := Option.some_injective I
  rw [coeff_rename_mapDomain some hi,Fintype.prod_option,
    Finsupp.mapDomain_of_notMem_range k none (by simp),pow_zero,one_mul]
  simp only [Finsupp.mapDomain_apply_of_injective hi,addSlot]
  exact hf k (mem_support_iff.mpr hk)

namespace Queries

variable (D : Queries hv Y) (η : integers hv) (r : Request hv Y)

def Supplies := ∃ f : MvPolynomial D.I (integers hv), Weighted hv D.u r.weight f ∧
  ∀ y, η ∣ r.signal y - eval (D.signal y) f

theorem supplies_push (h : D.Supplies η r) (g : Request hv Y) :
    (D.push g).Supplies η r := by
  obtain ⟨f,hf,hq⟩ := h
  refine ⟨rename some f,?_,fun y => ?_⟩
  · rw [show (D.push g).u = addSlot D.u g.weight by funext i; cases i <;> rfl]
    exact hf.push g.weight
  · erw [eval_rename]
    exact hq y

theorem supplies_extend (h : D.Supplies η r) (xs : List (Request hv Y)) :
    (D.extend xs).Supplies η r := by
  induction xs with
  | nil => exact h
  | cons g xs ih => exact supplies_push _ _ _ ih g

variable [Finite V] [Finite Y] (P : Price W v) (a b : S) (L : Layout S V)
  (T : V → Y → K) (hT : T ≠ 0)

theorem free_after (h : D.Supplies η r) (xs : List (Request hv Y)) :
    (D.readings P a b L T η hT).inc xs r = 0 := by
  let E := D.extend xs
  obtain ⟨f,hf,hq⟩ := D.supplies_extend η r h xs
  change (E.push r).value P a b L T η - E.value P a b L T η - deduction r P a b η = 0
  rw [value_push]
  exact polynomial_output P a b L T E.u η E.signal hT
    (fun i => (E.col i).pos) (fun i => (E.col i).small) r.weight r.pos r.small r.signal f hf hq

theorem free_bound (h : D.Supplies η r) (xs : List (Request hv Y)) :
    (D.readings P a b L T η hT).Bound xs r 0 :=
  fun _ => (D.free_after η r P a b L T hT h _).le

theorem erase_outputs (xs outputs : List (Request hv Y))
    (h : ∀ r ∈ outputs, D.Supplies η r) (g : Request hv Y) :
    let R := D.readings P a b L T η hT
    R.inc (outputs.foldl R.attach xs) g = R.inc xs g := by
  intro R
  have he := R.remove_many xs g outputs (fun _ => 0)
    (fun r hr => D.free_bound η r P a b L T hT (h r hr) xs)
  simpa [sub_eq_zero] using he

theorem batch_cost (xs outputs : List (Request hv Y))
    (h : ∀ r ∈ outputs, D.Supplies η r) :
    let R := D.readings P a b L T η hT
    R.gross (outputs.foldl R.attach xs) - R.gross xs = (outputs.map R.zeroCost).sum := by
  intro R
  induction outputs generalizing xs with
  | nil => simp
  | cons q qs ih =>
    have hq : R.inc xs q = 0 := D.free_after η q P a b L T hT (h q (by simp)) xs
    have hs := ih (R.attach xs q) (fun r hr => h r (List.mem_cons_of_mem _ hr))
    rw [List.foldl_cons,List.map_cons,List.sum_cons]
    unfold Readings.inc at hq
    linarith only [hq,hs]

def charge (xs : List (Request hv Y)) := (xs.map fun q => deduction q P a b η).sum

def net (xs : List (Request hv Y)) :=
  (D.extend xs).value P a b L T η - charge η P a b xs

theorem extend_append (xs ys : List (Request hv Y)) :
    D.extend (xs ++ ys) = (D.extend ys).extend xs := by
  simp only [extend,List.foldr_append]

include hT in
theorem net_perm {xs ys : List (Request hv Y)} (h : xs.Perm ys) :
    D.net η P a b L T xs = D.net η P a b L T ys := by
  unfold net charge
  rw [value_same _ _ P a b L T η hT (D.same_perm h),(h.map _).sum_eq]

include hT in
theorem net_append (xs ys zs : List (Request hv Y))
    (h : ∀ r ∈ ys, (D.extend xs).Supplies η r) :
    D.net η P a b L T (ys ++ zs ++ xs) = D.net η P a b L T (zs ++ xs) := by
  induction ys with
  | nil => simp
  | cons q qs ih =>
    refine Eq.trans ?_ (ih fun r hr => h r (List.mem_cons_of_mem _ hr))
    have he := (D.extend xs).free_after η q P a b L T hT (h q (by simp)) (qs ++ zs)
    change ((D.extend xs).extend (q :: (qs ++ zs))).value P a b L T η -
      ((D.extend xs).extend (qs ++ zs)).value P a b L T η - deduction q P a b η = 0 at he
    unfold net
    rw [D.extend_append _ xs,D.extend_append _ xs]
    simp only [charge,List.cons_append,List.map_cons,List.sum_cons]
    linarith only [he]

include hT in
theorem net_le_of_supplies (xs ys zs : List (Request hv Y))
    (h : ∀ r ∈ ys, (D.extend xs).Supplies η r) :
    D.net η P a b L T (zs ++ ys) ≤ D.net η P a b L T (zs ++ xs) := by
  rw [← D.net_append η P a b L T hT xs ys zs h]
  have perm : (ys ++ zs ++ xs).Perm (xs ++ (zs ++ ys)) :=
    List.perm_append_comm.trans (List.Perm.append_left _ List.perm_append_comm)
  rw [D.net_perm η P a b L T hT perm]
  clear h perm
  induction xs with
  | nil => simp
  | cons q qs ih =>
    refine ih.trans ?_
    have he := (D.readings P a b L T η hT).inc_nonneg (qs ++ (zs ++ ys)) q
    change 0 ≤ (D.extend (q :: (qs ++ (zs ++ ys)))).value P a b L T η -
      (D.extend (qs ++ (zs ++ ys))).value P a b L T η - deduction q P a b η at he
    simp only [net,charge,List.cons_append,List.map_cons,List.sum_cons]
    linarith only [he]

include hT in
theorem mutual_net (xs ys zs : List (Request hv Y))
    (hxy : ∀ r ∈ ys, (D.extend xs).Supplies η r)
    (hyx : ∀ r ∈ xs, (D.extend ys).Supplies η r) :
    D.net η P a b L T (zs ++ xs) = D.net η P a b L T (zs ++ ys) :=
  le_antisymm (D.net_le_of_supplies η P a b L T hT ys xs zs hyx)
    (D.net_le_of_supplies η P a b L T hT xs ys zs hxy)

end Queries
end FLT215.PowerShear.Jet

#print axioms FLT215.PowerShear.Jet.Weighted.push
#print axioms FLT215.PowerShear.Jet.Queries.supplies_extend
#print axioms FLT215.PowerShear.Jet.Queries.free_after
#print axioms FLT215.PowerShear.Jet.Queries.free_bound
#print axioms FLT215.PowerShear.Jet.Queries.erase_outputs
#print axioms FLT215.PowerShear.Jet.Queries.batch_cost
#print axioms FLT215.PowerShear.Jet.Queries.net_perm
#print axioms FLT215.PowerShear.Jet.Queries.net_append
#print axioms FLT215.PowerShear.Jet.Queries.net_le_of_supplies
#print axioms FLT215.PowerShear.Jet.Queries.mutual_net
