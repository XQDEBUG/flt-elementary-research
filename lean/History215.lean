import Edge215

/-! The row deduction at a birth skips exactly the increment of its own
step. Histories are read newest first. Zero is the first of 16 letters.
The label T includes the identity of a pair and its absolute band. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Edge

structure Step (T : Type) where
  op : Move
  band : T
  rise : Fin 16 → ℝ
  birth : ℝ

variable {T : Type}
abbrev History (T : Type) := List (Step T × Fin 16)

def depth (root : ℝ) : History T → ℝ
  | [] => root
  | (s,i) :: xs => depth root xs + s.rise i

def firstOnly {A : Type} (i : Fin 16) (a : A) : List A :=
  if i = 0 then [a] else []

def visible : History T → List T
  | [] => []
  | (s,i) :: xs => update s.op (visible xs) (firstOnly i s.band)

/-- Direct terminal formula. The accumulator holds all rises strictly
after the birth under consideration. The earlier depth uses all steps,
including those before the most recent erasure. -/
def feesAt (root : ℝ) : History T → ℝ → List (T × ℝ)
  | [], _ => []
  | (s,i) :: xs, a => update s.op (feesAt root xs (s.rise i + a))
      (firstOnly i (s.band, depth root xs + s.birth + a))

def raiseFee (a : ℝ) (z : T × ℝ) : T × ℝ := (z.1,z.2+a)

theorem fees_shift (root : ℝ) (xs : History T) (a b : ℝ) :
    feesAt root xs (a+b) = (feesAt root xs a).map (raiseFee b) := by
  induction xs generalizing a with
  | nil => rfl
  | cons z xs ih =>
    rcases z with ⟨s,i⟩
    rw [feesAt,feesAt,← add_assoc (s.rise i) a b,ih]
    cases s.op <;> by_cases hi : i = 0 <;>
      simp [update, firstOnly, hi, raiseFee, add_assoc]

theorem fee_tags (root : ℝ) (xs : History T) (a : ℝ) :
    (feesAt root xs a).map Prod.fst = visible xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons z xs ih =>
    rcases z with ⟨s,i⟩
    rw [feesAt,visible]
    cases s.op <;> by_cases hi : i = 0 <;> simp [update, firstOnly, hi, ih]

/-- Update as seen by the parent, with one increment per old deduction. -/
def parentFees (root : ℝ) (xs : History T) (s : Step T) (i : Fin 16) :=
  update s.op ((feesAt root xs 0).map (raiseFee (s.rise i)))
    (firstOnly i (s.band,depth root xs + s.birth))

theorem fee_edge (root : ℝ) (xs : History T) (s : Step T) (i : Fin 16) :
    parentFees root xs s i = feesAt root ((s,i) :: xs) 0 := by
  unfold parentFees
  rw [feesAt,← fees_shift,zero_add,add_zero,add_zero]

variable {B U O K D : Type} [Fintype B] [CommSemiring K]

structure Request (B U O T D K : Type) where
  origin : U → O
  marks : U → B → Fin 16 → List (T × D)
  deductions : B → Fin 16 → List (T × ℝ)
  depths : B → Fin 16 → ℝ
  output : U → B → Fin 16 → K

variable (root : ℝ) (hist : B → History T) (s : Step T) (o : U → O)
  (signal : U → B → Fin 16 → T → D) (p : B → B → K)
  (m : Fin 16 → Fin 16 → K) (x : U → B → Fin 16 → K)

def parentTest : Request B U O T D K where
  origin := o
  marks u b a := update s.op ((visible (hist b)).map fun t => (t,signal u b a t))
    (firstOnly a (s.band,signal u b a s.band))
  deductions i c := parentFees root (hist i) s c
  depths i c := depth root (hist i) + s.rise c
  output u i c := ∑ a, m c a * ∑ b, p i b * x u b a

def childTest : Request B U O T D K where
  origin := o
  marks u b a := (visible ((s,a) :: hist b)).map fun t => (t,signal u b a t)
  deductions i c := feesAt root ((s,c) :: hist i) 0
  depths i c := depth root ((s,c) :: hist i)
  output u i c := ∑ z : B × Fin 16, (p i z.1 * m c z.2) * x u z.1 z.2

theorem history_edge : parentTest root hist s o signal p m x =
    childTest root hist s o signal p m x := by
  have hm : (parentTest root hist s o signal p m x).marks =
      (childTest root hist s o signal p m x).marks := by
    funext u b a
    simp only [parentTest,childTest,visible]
    cases s.op <;> by_cases ha : a = 0 <;> simp [update,firstOnly,ha]
  have hf : (parentTest root hist s o signal p m x).deductions =
      (childTest root hist s o signal p m x).deductions :=
    funext fun i => funext fun c => fee_edge root (hist i) s c
  have hr : (parentTest root hist s o signal p m x).output =
      (childTest root hist s o signal p m x).output := by
    funext u i c
    simp only [parentTest,childTest,Finset.mul_sum,Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [← mul_assoc, mul_comm (m c a)]
  simp only [parentTest,childTest,depth] at hm hf hr ⊢
  rw [hm,hf,hr]

theorem history_price (corrected : Request B U O T D K → ℝ) (den : ℝ) :
    corrected (parentTest root hist s o signal p m x) / den =
      16 * (corrected (childTest root hist s o signal p m x) / (16 * den)) := by
  rw [history_edge]
  exact normalization _ _ _ (by norm_num)

end FLT215.Edge

#print axioms FLT215.Edge.fees_shift
#print axioms FLT215.Edge.fee_tags
#print axioms FLT215.Edge.fee_edge
#print axioms FLT215.Edge.history_edge
#print axioms FLT215.Edge.history_price
