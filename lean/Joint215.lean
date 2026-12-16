import Sampling215
import Passage215
import Retained215

/-! Common samples, corrected readings and passage for a finite list.
`one_table` is the arithmetic single-table problem. A draw contains all
places. Its probability is chosen before the precision L. `supply` below
has to be proved from finite-ring operations for the particular tree. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open Set Filter Topology
open scoped Classical

universe u

structure TableModel (T : Type u) (Ω : Type) where
  loss : T → Ω → ℝ
  unit : T
  zero : ∀ p, loss unit p = 0
  prod : T → T → T
  add : ∀ x y p, loss (prod x y) p = loss x p + loss y p
  one_table : ∀ x, ∃ p, loss x p ≤ 0

variable {T : Type u} {Ω I C J E : Type}

namespace TableModel
variable (M : TableModel T Ω)

theorem power (x : T) (n : ℕ) : ∃ y, ∀ p, M.loss y p = n * M.loss x p := by
  induction n with
  | zero => exact ⟨M.unit,fun p => by simp [M.zero]⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih
    exact ⟨M.prod y x, fun p => by rw [M.add,hy,Nat.cast_succ,add_mul,one_mul]⟩

theorem simultaneous_product (X : I → T) (n : I → ℕ) (s : Finset I) :
    ∃ y, ∀ p, M.loss y p = ∑ i ∈ s, (n i : ℝ) * M.loss (X i) p := by
  induction s using Finset.induction_on with
  | empty => exact ⟨M.unit,fun p => by simp [M.zero]⟩
  | insert i s h ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨y,hy⟩ := M.power (X i) (n i)
    exact ⟨M.prod y z, fun p => by rw [M.add,hy,hz,Finset.sum_insert h]⟩

structure Sample [Fintype I] (X : I → T) where
  n : ℕ
  size : n ≤ Fintype.card I
  w : Fin n → ℝ
  pos : ∀ d, 0 < w d
  total : ∑ d, w d = 1
  point : Fin n → Ω
  valid : ∀ i, ∑ d, w d * M.loss (X i) (point d) ≤ 0

variable [Fintype I] {X : I → T}

theorem choose_sample [Nonempty I] (X : I → T)
    (compact : IsCompact (range (fun p i => M.loss (X i) p))) :
    Nonempty (M.Sample X) := by
  have h : ∀ n : I → ℕ, ∃ p, ∑ i, (n i : ℝ) * M.loss (X i) p ≤ 0 := by
    intro n
    obtain ⟨y,hy⟩ := M.simultaneous_product X n Finset.univ
    obtain ⟨p,hp⟩ := M.one_table y
    exact ⟨p,(hy p).symm.trans_le hp⟩
  obtain ⟨D,_,w,p,hc,hw,hs,he⟩ := integer_mixture (fun p i => M.loss (X i) p) compact h
  let e := (Fintype.equivFin D).symm
  exact ⟨⟨Fintype.card D,hc,w ∘ e,fun d => hw _,(e.sum_comp w).trans hs,p ∘ e,
    fun i => (e.sum_comp (fun d => w d * M.loss (X i) (p d))).trans_le (he i)⟩⟩

variable {M}

def Sample.draw (S : M.Sample X) (price : Ω → C → ℝ) : Draw C :=
  ⟨S.n,S.w,fun d => (S.pos d).le,S.total,price ∘ S.point⟩

/-- The same draw controls any nonnegative combination of the table
defects, with an additional affine inequality evaluated before averaging. -/
theorem Sample.transfer (S : M.Sample X) (price : Ω → C → ℝ) (A : Comparison C)
    (b : I → ℝ) (hb : ∀ i, 0 ≤ b i) (r : ℝ)
    (h : ∀ p, A.eval (price p) ≤ (∑ i, b i * M.loss (X i) p) + r) :
    A.eval (S.draw price).mean ≤ r := by
  have bound := (S.draw price).bound A
    (fun d => (∑ i, b i * M.loss (X i) (S.point d)) + r) (fun d => h _)
  refine bound.trans ?_
  change (∑ d, S.w d * ((∑ i, b i * M.loss (X i) (S.point d)) + r)) ≤ r
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,S.total,one_mul]
  refine add_le_of_nonpos_left ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_nonpos fun i _ => ?_
  have le := mul_nonpos_of_nonneg_of_nonpos (hb i) (S.valid i)
  rw [Finset.mul_sum] at le
  exact (Finset.sum_congr rfl fun d _ => mul_left_comm (S.w d) (b i)
    (M.loss (X i) (S.point d))).trans_le le

end TableModel

abbrev Outer := ℝ × ℕ × ℕ
def outer (s : Stage) : Outer := (s.1,s.2.1,s.2.2.1)

structure Experiment (T : Type u) (Ω I C : Type) where
  M : TableModel T Ω
  input : I → T
  compact : IsCompact (range (fun p i => M.loss (input i) p))
  read : ℕ → Ω → C → ℝ

variable [Fintype I]

def Experiment.atPrecision (A : Experiment T Ω I C) (S : A.M.Sample A.input)
    (L : ℕ) : Draw C := S.draw (A.read L)

theorem Experiment.bounded (A : Experiment T Ω I C) (S : A.M.Sample A.input)
    (L : ℕ) (lo hi : C → ℝ) (h : ∀ p, A.read L p ∈ Icc lo hi) :
    (A.atPrecision S L).mean ∈ Icc lo hi := by
  have eq (x : ℝ) : ∑ d, S.w d * x = x := by rw [← Finset.sum_mul,S.total,one_mul]
  constructor
  · intro c
    exact (eq (lo c)).symm.trans_le (Finset.sum_le_sum fun d _ =>
      mul_le_mul_of_nonneg_left ((h (S.point d)).1 c) (S.pos d).le)
  · intro c
    exact (Finset.sum_le_sum fun d _ =>
      mul_le_mul_of_nonneg_left ((h (S.point d)).2 c) (S.pos d).le).trans_eq (eq (hi c))

/-- One vector of samples per outer index, shared by all affine comparisons
and every inner precision. The output is a cluster point of those net prices. -/
theorem joint_passage [Nonempty I] (U : Outer → Experiment T Ω I C)
    (lo hi : C → ℝ) (A : J → Comparison C) (terms : J → Finset E)
    (cost : J → E → ℝ) (e : J → E → Stage → ℝ)
    (box : ∀ᶠ s in stages, ∀ p, (U (outer s)).read s.2.2.2 p ∈ Icc lo hi)
    (vanish : ∀ j, ∀ k ∈ terms j, Tendsto (e j k) stages (𝓝 0))
    (supply : ∀ j, ∀ᶠ s in stages, ∃ b : I → ℝ, (∀ i, 0 ≤ b i) ∧ ∀ p,
      (A j).eval ((U (outer s)).read s.2.2.2 p) ≤
        (∑ i, b i * (U (outer s)).M.loss ((U (outer s)).input i) p) +
          ∑ k ∈ terms j, cost j k * e j k s) :
    ∃ (S : ∀ o, (U o).M.Sample (U o).input) (w : C → ℝ), w ∈ Icc lo hi ∧
      MapClusterPt w stages (fun s => ((U (outer s)).atPrecision (S (outer s)) s.2.2.2).mean) ∧
      ∀ j, (A j).eval w ≤ 0 := by
  let S := fun o => Classical.choice ((U o).M.choose_sample (U o).input (U o).compact)
  let D := fun s => (U (outer s)).atPrecision (S (outer s)) s.2.2.2
  refine ⟨S,passage215 D lo hi ?_ A terms cost e vanish ?_⟩
  · exact box.mono fun s h => (U (outer s)).bounded (S (outer s)) _ _ _ h
  · intro j
    filter_upwards [supply j] with s h
    obtain ⟨b,hb,hp⟩ := h
    exact (S (outer s)).transfer _ (A j) b hb _ hp

end FLT215

#print axioms FLT215.TableModel.choose_sample
#print axioms FLT215.TableModel.Sample.transfer
#print axioms FLT215.joint_passage
