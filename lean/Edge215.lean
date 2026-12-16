import Passage215
import Retained215

/-! A single edge in Section 21.1. Both descriptions are functions on
the original assignments. The old markers live on the column letters,
and the deduction indices live on the rows. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Edge

inductive Move where
  | retain
  | mark
  | erase

variable {U A B I C Z M : Type} [Fintype A] [Fintype B]

structure Record (U Z M I C : Type) where
  origin : U → Z
  marks : List (U → M)
  deductions : List M
  row : U → I → C → ℤ

def update (op : Move) (old fresh : List M) : List M :=
  match op with
  | .retain => old
  | .mark => old ++ fresh
  | .erase => []

def parentRow (p : I → B → ℤ) (m : C → A → ℤ) (x : U → B → A → ℤ)
    (u : U) (i : I) (c : C) : ℤ :=
  ∑ a, m c a * ∑ b, p i b * x u b a

def childRow (p : I → B → ℤ) (m : C → A → ℤ) (x : U → B → A → ℤ)
    (u : U) (i : I) (c : C) : ℤ :=
  ∑ z : B × A, (p i z.1 * m c z.2) * x u z.1 z.2

variable (op : Move) (o : U → Z) (prior fresh : List (U → M)) (fees addFees : List M)
  (p : I → B → ℤ) (m : C → A → ℤ) (x : U → B → A → ℤ)

def parent : Record U Z M I C :=
  ⟨o, update op prior fresh, update op fees addFees, parentRow p m x⟩

def child : Record U Z M I C :=
  ⟨o, update op prior fresh, update op fees addFees, childRow p m x⟩

theorem record_eq : parent op o prior fresh fees addFees p m x =
    child op o prior fresh fees addFees p m x := by
  have h : parentRow p m x = childRow p m x := by
    funext u i c
    exact tensor_row (m c) (p i) (x u)
  unfold parent child
  rw [h]

/-- All later pullbacks and auxiliary data can be included in `price`.
The same function must be used on both records. -/
theorem price_eq (price : Record U Z M I C → ℝ) (den : ℝ) :
    price (parent op o prior fresh fees addFees p m x) / den =
      16 * (price (child op o prior fresh fees addFees p m x) / (16 * den)) := by
  rw [record_eq]
  exact normalization _ _ _ (by norm_num)

variable {E J : Type}

/-- Two passes through a common record. Only the signed, corrected prices
are passed to the cluster point. The common raw term can be unbounded. -/
theorem at_cluster {F : Filter J} (v : J → E → ℝ) {w : E → ℝ}
    (cluster : MapClusterPt w F v)
    (left right : I → E) (raw a b : I → J → ℝ)
    (ea : ∀ i, Filter.Tendsto (a i) F (nhds 0))
    (eb : ∀ i, Filter.Tendsto (b i) F (nhds 0))
    (ha : ∀ i, ∀ᶠ j in F, |v j (left i) - raw i j| ≤ a i j)
    (hb : ∀ i, ∀ᶠ j in F, |16 * v j (right i) - raw i j| ≤ b i j) :
    ∀ i, w (left i) = 16 * w (right i) := by
  let d (i : I) (u : E → ℝ) := |u (left i) - 16 * u (right i)|
  have hc (i : I) : Continuous (d i) :=
    ((continuous_apply (left i)).sub (continuous_const.mul (continuous_apply (right i)))).abs
  have he (i : I) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in F, d i (v j) ≤ ε := by
    have h : Filter.Tendsto (fun j => a i j + b i j) F (nhds 0) := by
      simpa only [add_zero] using (ea i).add (eb i)
    filter_upwards [ha i, hb i, h.eventually_lt_const hε] with j hj hk hl
    rw [abs_sub_comm] at hk
    exact (abs_sub_le _ (raw i j) _).trans ((add_le_add hj hk).trans hl.le)
  intro i
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  change d i w ≤ 0
  by_contra! bad
  obtain ⟨ε,hε,hlt⟩ := exists_between bad
  have h : ∀ᶠ u in nhds w, ε < d i u := (hc i).continuousAt.tendsto.eventually_const_lt hlt
  obtain ⟨_,lt,le⟩ := ((cluster.frequently h).and_eventually (he i ε hε)).exists
  exact lt.not_ge le

theorem edges_at_limit {F : Filter J} [F.NeBot] (v : J → E → ℝ)
    (lo hi : E → ℝ) (box : ∀ᶠ j in F, v j ∈ Set.Icc lo hi)
    (left right : I → E) (raw a b : I → J → ℝ)
    (ea : ∀ i, Filter.Tendsto (a i) F (nhds 0))
    (eb : ∀ i, Filter.Tendsto (b i) F (nhds 0))
    (ha : ∀ i, ∀ᶠ j in F, |v j (left i) - raw i j| ≤ a i j)
    (hb : ∀ i, ∀ᶠ j in F, |16 * v j (right i) - raw i j| ≤ b i j) :
    ∃ w ∈ Set.Icc lo hi, MapClusterPt w F v ∧ ∀ i, w (left i) = 16 * w (right i) := by
  obtain ⟨w,hw,hc⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently box.frequently
  exact ⟨w,hw,hc,at_cluster v hc left right raw a b ea eb ha hb⟩

end FLT215.Edge

#print axioms FLT215.Edge.record_eq
#print axioms FLT215.Edge.price_eq
#print axioms FLT215.Edge.at_cluster
#print axioms FLT215.Edge.edges_at_limit
