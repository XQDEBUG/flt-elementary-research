import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Order.Filter.Curry
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite-list passage of Section 21. The inequalities at a draw
are inputs. They are evaluated on a single vector of corrected prices.
The conclusion retains a cluster point of those very vectors. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open Filter Set Topology

abbrev Stage := ℝ × ℕ × ℕ × ℕ

def stages : Filter Stage :=
  (𝓝[>] (0 : ℝ)).curry ((atTop : Filter ℕ).curry ((atTop : Filter ℕ).curry atTop))

theorem stages_order (p : Stage → Prop) :
    (∀ᶠ u in stages, p u) ↔
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ S in atTop, ∀ᶠ b in atTop, ∀ᶠ L in atTop, p (δ,S,b,L) :=
  Iff.rfl

instance stages_ne : stages.NeBot := by
  apply neBot_iff.mpr
  intro h
  have hf : ∀ᶠ _ in stages, False := by rw [h]; simp
  obtain ⟨_, hS⟩ := ((stages_order _).mp hf).exists
  obtain ⟨_, hb⟩ := hS.exists
  obtain ⟨_, hL⟩ := hb.exists
  exact hL.exists.choose_spec

/-- This single extraction works also on a countable exhaustion. A fixed
inequality need only hold eventually and may use its own threshold. -/
theorem common_limit {J I C : Type} (F : Filter J) [F.NeBot]
    (v : J → C → ℝ) (lo hi : C → ℝ)
    (box : ∀ᶠ j in F, v j ∈ Icc lo hi)
    (A : I → (C → ℝ) → ℝ) (cont : ∀ i, Continuous (A i))
    (error : ∀ i ε, 0 < ε → ∀ᶠ j in F, A i (v j) ≤ ε) :
    ∃ w ∈ Icc lo hi, MapClusterPt w F v ∧ ∀ i, A i w ≤ 0 := by
  obtain ⟨w, hw, hc⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently box.frequently
  refine ⟨w, hw, hc, fun i => ?_⟩
  by_contra! bad
  obtain ⟨ε, hε, he⟩ := exists_between bad
  have ho : ∀ᶠ y in 𝓝 w, ε < A i y :=
    (cont i).continuousAt.tendsto.eventually_const_lt he
  obtain ⟨j, lt, le⟩ := ((hc.frequently ho).and_eventually (error i ε hε)).exists
  exact lt.not_ge le

structure Comparison (C : Type) where
  terms : Finset C
  coeff : C → ℝ
  const : ℝ

def Comparison.eval {C : Type} (A : Comparison C) (v : C → ℝ) : ℝ :=
  (∑ c ∈ A.terms, A.coeff c * v c) + A.const

theorem Comparison.cont {C : Type} (A : Comparison C) : Continuous A.eval := by
  unfold eval
  exact (continuous_finsetSum _ fun c _ => continuous_const.mul (continuous_apply c)).add
    continuous_const

structure Draw (C : Type) where
  count : ℕ
  weight : Fin count → ℝ
  nonneg : ∀ d, 0 ≤ weight d
  total : ∑ d, weight d = 1
  price : Fin count → C → ℝ

variable {C I E : Type}
def Draw.mean (D : Draw C) (c : C) := ∑ d, D.weight d * D.price d c

theorem Draw.affine (D : Draw C) (A : Comparison C) :
    A.eval D.mean = ∑ d, D.weight d * A.eval (D.price d) := by
  unfold Comparison.eval mean
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, D.total, one_mul]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => mul_left_comm _ _ _

theorem Draw.bound (D : Draw C) (A : Comparison C) (e : Fin D.count → ℝ)
    (h : ∀ d, A.eval (D.price d) ≤ e d) :
    A.eval D.mean ≤ ∑ d, D.weight d * e d := by
  rw [D.affine]
  exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (h d) (D.nonneg d)

/-- A replacement type is indexed by `e`. Only the sum of errors over
the whole operation is required when the number of internal steps varies.
The factors in `cost` can include multiplicity and absolute coefficient.
The real cut loss is part of `A.const`, never sent to zero. -/
theorem passage215 (D : Stage → Draw C) (lo hi : C → ℝ)
    (box : ∀ᶠ j in stages, (D j).mean ∈ Icc lo hi)
    (A : I → Comparison C) (terms : I → Finset E) (cost : I → E → ℝ)
    (e : I → E → Stage → ℝ)
    (vanish : ∀ i, ∀ k ∈ terms i, Tendsto (e i k) stages (𝓝 0))
    (estimate : ∀ i, ∀ᶠ j in stages,
      (A i).eval (D j).mean ≤ ∑ k ∈ terms i, cost i k * e i k j) :
    ∃ w ∈ Icc lo hi, MapClusterPt w stages (fun j => (D j).mean) ∧
      ∀ i, (A i).eval w ≤ 0 := by
  refine common_limit stages (fun j => (D j).mean) lo hi box (fun i => (A i).eval)
    (fun i => (A i).cont) ?_
  intro i ε hε
  have ht : Tendsto (fun j => ∑ k ∈ terms i, cost i k * e i k j) stages (𝓝 0) := by
    simpa only [mul_zero, Finset.sum_const_zero] using
      (tendsto_finsetSum (terms i) fun k hk => (vanish i k hk).const_mul (cost i k))
  exact ((estimate i).and (ht.eventually_lt_const hε)).mono fun _ h => h.1.trans h.2.le

/-- Equality of the actual unnormalized integer rows at every edge. -/
theorem tensor_row {A B : Type} [Fintype A] [Fintype B]
    (m : A → ℤ) (p : B → ℤ) (x : B → A → ℤ) :
    (∑ a, m a * ∑ b, p b * x b a) =
      ∑ z : B × A, (p z.1 * m z.2) * x z.1 z.2 := by
  simp only [Finset.mul_sum, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end FLT215

#print axioms FLT215.common_limit
#print axioms FLT215.Draw.affine
#print axioms FLT215.Draw.bound
#print axioms FLT215.passage215
#print axioms FLT215.tensor_row
