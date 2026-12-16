import PrimeStage215
import MixedReadings215

/-! Change the duplicate root to zero with its indicator retained. The
   same background, rear variables and later requests occur on both sides. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Jet.Queries
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal
open Tables.GridFinite Tables.GridFinite.Precision Rectangle PrimeLetters Filter Topology
open scoped Classical

variable {I V Z K : Type} [Field K] {v : AbsoluteValue K ℝ} {hv : IsNonarchimedean v}
  [Fintype I] {E : I → Type} [∀ i, Finite (E i)] [Finite V] [Finite Z]
  (D : Queries hv Z) (A : Block hv Plane E) (P : PlanePrice v)
  (a b : Plane) (L : Layout Plane V) (T : V → Z → K) (f : Z → ∀ i, E i)
  (η : integers hv) (x y : Plane → Plane) (rate : ℝ) (hT : T ≠ 0)

include hT in
theorem shift_mixed (r : Request hv Z) (g g' : Z → integers hv)
    (hs : ∀ z, η ∣ g' z - (g z + r.signal z)) :
    let ask := fun u => Request.mk r.weight r.pos r.small u
    ((D.push r).push (ask g')).mixed A P a b L (marked T f) η =
      ((D.push r).push (ask g)).mixed A P a b L (marked T f) η := by
  intro ask
  have hr : (D.push r).Supplies η r := (D.push r).supplies_column η none
  have he := (D.push r).mixed_shear A P a b L (marked T f) η id
    (marked_ne T f hT) r hr [] g g' hs
  have aux (a b c : ℝ) (h : a - c = b - c) : a = b := by linarith
  exact aux _ _ (charge η P a b [ask g]) he

include hT in
theorem recorded_shift (r : Request hv Z) (g g' : Z → integers hv)
    (hs : ∀ z, η ∣ g' z - (g z + r.signal z)) (xs : List (Request hv Z)) :
    let ask := fun u => Request.mk r.weight r.pos r.small u
    D.reading A P a b L T f η x y rate (ask g' :: r :: xs) =
    D.reading A P a b L T f η x y rate (ask g :: r :: xs) := by
  intro ask
  unfold reading
  apply congrArg (limUnder atTop)
  funext R
  exact congrArg (fun c => c - charge η P a b (ask g :: r :: xs) - A.deduction P -
    (D.asBlock a b η).deduction P - R * rate)
    ((D.extend xs).shift_mixed A P a b (L.map (x + R • y)) T f η hT r g g' hs)

variable {B F : Type} [Field F] [Field B] [CharZero B] {p : Nat.Primes}
  (N : LocalModel B p) (k : LocalModel.ι B) (ι : F →+* B) (n : ℕ)
  (u : B) (hu : 0 < N.av u) (hs : N.av u < 1) (z : Z → Symbol F p n)

def atSlot (g : Z → N.R k) : Request N.ultra Z := ⟨u,hu,hs,fun t => Lab.rep N k (g t)⟩

def indicator := atSlot N k u hu hs (fun t => if z t = none then 1 else 0)
def duplicate := atSlot N k u hu hs (fun t => N.red k (ι (Fourier.slotValue (z t))))
def distinct := atSlot N k u hu hs (fun t => inStage N k ι n (z t))

variable [CharZero F] [IsAlgClosed F]

theorem indicator_eq (hk : StageSlot N k ι n) (t : Z) :
    Lab.level N k ∣ (duplicate N k ι n u hu hs z).signal t -
      ((distinct N k ι n u hu hs z).signal t + (indicator N k n u hu hs z).signal t) := by
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq]
  change reduce (Lab.level N k) (Lab.rep N k (N.red k (ι (Fourier.slotValue (z t))))) =
    reduce (Lab.level N k) (_ + _)
  rw [map_add]
  exact (congrArg (Lab.encode N k) (hk.2.2.2.1 (z t))).trans (map_add (Lab.encode N k) _ _)

theorem slot_change (hk : StageSlot N k ι n) (D : Queries N.ultra Z)
    (C : Block N.ultra Plane E) (T : V → Z → B) (hne : T ≠ 0) (xs : List (Request N.ultra Z)) :
    D.reading C N.price a b L T f (Lab.level N k) x y rate
      (duplicate N k ι n u hu hs z :: indicator N k n u hu hs z :: xs) =
    D.reading C N.price a b L T f (Lab.level N k) x y rate
      (distinct N k ι n u hu hs z :: indicator N k n u hu hs z :: xs) :=
  D.recorded_shift C N.price a b L T f (Lab.level N k) x y rate hne
    (indicator N k n u hu hs z) (distinct N k ι n u hu hs z).signal
    (duplicate N k ι n u hu hs z).signal (indicator_eq N k ι n u hu hs z hk) xs

theorem one_flag_cost (hk : StageSlot N k ι n) (D : Queries N.ultra Z)
    (C : Block N.ultra Plane E) (T : V → Z → B) (hne : T ≠ 0) (xs : List (Request N.ultra Z))
    (G : Queries N.ultra Z) {c : ℝ}
    (ht : Tendsto (G.path N.price a b L T (Lab.level N k) x y rate) atTop (𝓝 c)) :
    let read := D.reading C N.price a b L T f (Lab.level N k) x y rate
    let r := indicator N k n u hu hs z
    let s := duplicate N k ι n u hu hs z
    let t := distinct N k ι n u hu hs z
    |read (s :: xs) - read (t :: xs)| ≤
      max (read (r :: s :: xs) - read (s :: xs)) (read (r :: t :: xs) - read (t :: xs)) := by
  intro read r s t
  have swap (g) : read (r :: g :: xs) = read (g :: r :: xs) :=
    D.reading_perm C N.price a b L T f (Lab.level N k) x y rate (List.Perm.swap g r xs) hne
  have eq : read (r :: s :: xs) = read (r :: t :: xs) :=
    (swap s).trans ((slot_change a b L f x y rate N k ι n u hu hs z hk D C T hne xs).trans (swap t).symm)
  have mono (g) : read (g :: xs) ≤ read (r :: g :: xs) := by
    have he := D.reading_directed C N.price a b L T f (Lab.level N k) x y rate [r]
      hne G ht [] (g :: xs) (by simp)
    rw [List.append_nil,D.reading_perm C N.price a b L T f (Lab.level N k) x y rate
      List.perm_append_comm hne] at he
    exact he
  apply abs_le.mpr
  exact ⟨neg_le.mpr (by rw [neg_sub]; exact le_max_of_le_left (by linarith only [eq,mono t])),
    le_max_of_le_right (by linarith only [eq,mono s])⟩

end FLT215.PowerShear.Jet.Queries

#print axioms FLT215.PowerShear.Jet.Queries.shift_mixed
#print axioms FLT215.PowerShear.Jet.Queries.recorded_shift
#print axioms FLT215.PowerShear.Jet.Queries.indicator_eq
#print axioms FLT215.PowerShear.Jet.Queries.slot_change
#print axioms FLT215.PowerShear.Jet.Queries.one_flag_cost
