import Retained215
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Terminal reordering of factors on the same assignment array. -/

set_option autoImplicit false
namespace FLT215.TerminalOrder
noncomputable section

/- A test of the short abstract interface. This model has no tensor representation. -/
def delayed : Readings (ℕ × ℝ × ℝ × ℝ) ℝ where
  gross b := b.2.2.2
  attach b f := (b.1+1, f, b.2.1, b.2.2.2 + if b.1 = 2 then |b.2.2.1| else 0)
  zeroCost _ := 0
  commute _ _ _ := rfl
  nonneg := by
    intro b f
    apply add_le_add_right
    split
    · exact abs_nonneg _
    · exact le_rfl

theorem last_two_insufficient :
    let b : ℕ × ℝ × ℝ × ℝ := (0,0,0,0)
    let bill := fun xs : List ℝ => delayed.gross (xs.foldl delayed.attach b)
    bill [0,1] = bill [1,0] ∧ bill [0,1,0] = 0 ∧ bill [1,0,0] = 1 ∧
      bill ([0] ++ [1,0,0]) < bill [1,0,0] := by
  simp [delayed]

variable {U X K R : Type} [Fintype U] [CommSemiring K]

/-- For the two full orders the assignment set, all rear indices and the
table layout are fixed. Even correlated factors use the same assignment. -/
def body (base : U → X → K) (factor : R → U → X → K) (xs : List R) (x : X) : K :=
  ∑ u, base u x * (xs.map (fun r => factor r u x)).prod

theorem swap_blocks (base : U → X → K) (factor : R → U → X → K) (cuts mix : List R) :
    body base factor (cuts ++ mix) = body base factor (mix ++ cuts) := by
  funext x
  unfold body
  refine Finset.sum_congr rfl fun u _ => congrArg (base u x * ·) ?_
  rw [List.map_append,List.map_append,List.prod_append,List.prod_append,mul_comm]

def net (gross : List R → ℝ) (deduct : R → ℝ) (xs : List R) : ℝ :=
  gross xs - (xs.map deduct).sum

/-- Each cut is charged at the prefix where its independent tuple is
introduced. The bound for the entire cut list may be nonuniform. -/
theorem append_lower (gross : List R → ℝ) (deduct fee : R → ℝ) (xs cuts : List R)
    (step : ∀ ys r zs, cuts = ys ++ r :: zs →
      gross (xs ++ ys) + deduct r ≤ gross (xs ++ ys ++ [r]) + fee r) :
    net gross deduct xs ≤ net gross deduct (xs ++ cuts) + (cuts.map fee).sum := by
  induction cuts generalizing xs with
  | nil => simp
  | cons r rs ih =>
    have h₁ : net gross deduct xs ≤ net gross deduct (xs ++ [r]) + fee r := by
      have h := step [] r rs rfl
      simp only [List.append_nil] at h
      simp only [net,List.map_append,List.sum_append,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,add_zero]
      linarith only [h]
    have h₂ := ih (xs ++ [r]) (by
      intro ys t zs he
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        step (r :: ys) t zs (by simp only [List.cons_append,he]))
    simp only [List.append_assoc,List.cons_append,List.nil_append] at h₂
    rw [List.map_cons,List.sum_cons]
    linarith only [h₁,h₂]

theorem terminal_reorder (base : U → X → K) (factor : R → U → X → K)
    (price : (X → K) → ℝ) (gross : List R → ℝ) (deduct fee : R → ℝ) (cuts mix : List R)
    (forward : gross (cuts ++ mix) = price (body base factor (cuts ++ mix)))
    (backward : gross (mix ++ cuts) = price (body base factor (mix ++ cuts)))
    (step : ∀ ys r zs, cuts = ys ++ r :: zs →
      gross (mix ++ ys) + deduct r ≤ gross (mix ++ ys ++ [r]) + fee r) :
    net gross deduct mix ≤ net gross deduct (cuts ++ mix) + (cuts.map fee).sum := by
  refine (append_lower gross deduct fee mix cuts step).trans_eq ?_
  rw [net, net, forward, backward, swap_blocks base factor cuts mix,
    List.map_append, List.map_append, List.sum_append, List.sum_append, add_comm
      ((mix.map deduct).sum) ((cuts.map deduct).sum)]

theorem count_error (cuts : List R) (fee : R → ℝ) (q n : ℕ) (e : ℝ)
    (size : cuts.length = 2*q*n) (h : ∀ r ∈ cuts, fee r ≤ e) :
    (cuts.map fee).sum ≤ 2*(q:ℝ)*n*e := by
  have bound (xs : List R) (hx : ∀ r ∈ xs, fee r ≤ e) :
      (xs.map fee).sum ≤ (xs.length:ℝ)*e := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
      exact add_le_add (ih (fun r hr => hx r (List.mem_cons_of_mem a hr))) (hx a (by simp))
  simpa only [size,Nat.cast_mul,Nat.cast_ofNat] using bound cuts h

end
end FLT215.TerminalOrder

#print axioms FLT215.TerminalOrder.last_two_insufficient
#print axioms FLT215.TerminalOrder.swap_blocks
#print axioms FLT215.TerminalOrder.append_lower
#print axioms FLT215.TerminalOrder.terminal_reorder
#print axioms FLT215.TerminalOrder.count_error
