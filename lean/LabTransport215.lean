import QueryTransport215

/-! Use the actual finite ring, reduction map and lifts of a single lab.
Only the raw signals have to lie in the stage subring. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Jet.Transfer
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal
open Tables Tables.GridFinite Tables.GridFinite.Precision Rectangle
open scoped Classical

variable {V Y K B : Type} [Field K] [Field B] [CharZero B] {p : Nat.Primes}
  {v : AbsoluteValue K ℝ} {hv : IsNonarchimedean v}
  (M : LocalModel B p) (i : LocalModel.ι B)
  (φ : K →+* B) (iso : ∀ x, M.av (φ x) = v x)
  (η : integers hv) (stage : φ η.val = (Lab.level M i).val)
  (D : Queries hv Y) (raw : Y → D.I → integers hv)
  (cover : ∀ y j, φ (raw y j).val ∈ M.S i)
  (old : ∀ y j, reduce η (D.signal y j) = reduce η (raw y j))

def labGroup : Queries M.ultra Y where
  I := D.I
  col j := ⟨φ (D.u j),(D.col j).pos.trans_eq (iso _).symm,(iso _).trans_lt (D.col j).small,
    fun y => Lab.rep M i (M.red i (φ (raw y j).val))⟩

include stage in
theorem int_level : intMap φ iso M.ultra η = Lab.level M i := Subtype.ext stage

include stage in
theorem image_residue (x y : integers hv) (h : reduce η x = reduce η y) :
    reduce (Lab.level M i) (intMap φ iso M.ultra x) =
      reduce (Lab.level M i) (intMap φ iso M.ultra y) := by
  have hpos := (M.threshold_pos i).trans_eq (Lab.level_abs M i).symm
  have hh : 0 < v η.val := by rw [← iso,stage]; exact hpos
  apply (reduce_eq _ hpos _ _).mpr
  change M.av (φ x.val - φ y.val) ≤ _
  rw [← map_sub,← stage,iso,iso]
  exact (reduce_eq _ hh _ _).mp h

include cover old stage in
theorem lab_residues : (labGroup M i φ iso D raw).SameResidues
    (group φ iso M.ultra D) (Lab.level M i) := by
  refine ⟨Equiv.refl _,fun j => ⟨rfl,fun y => ?_⟩⟩
  exact (Lab.code_red M i (cover y j)).trans
    (image_residue M i φ iso η stage _ _ (old y j)).symm

variable [Finite V] [Finite Y] (P : PlanePrice v)
  (preserve : ∀ {X : Type} [Finite X] (N : Layout Plane X) (f : X → K),
    M.price.real N (φ ∘ f) = P.real N f)
  (a b : Plane) (L : Layout Plane V) (T : V → Y → K)

theorem image_ne (hT : T ≠ 0) : (fun z y => φ (T z y)) ≠ 0 := by
  intro h
  apply hT
  funext z y
  exact φ.injective ((congrFun (congrFun h z) y).trans (map_zero φ).symm)

include cover old stage preserve in
theorem lab_net (hT : T ≠ 0) (xs : List (Request hv Y)) :
    (labGroup M i φ iso D raw).net (Lab.level M i) M.price a b L
      (fun z y => φ (T z y)) (xs.map (req φ iso M.ultra)) = D.net η P a b L T xs := by
  rw [Queries.net_residues _ _ _ _ _ _ _ _ (image_ne φ T hT)
    (lab_residues M i φ iso η stage D raw cover old)]
  rw [← int_level M i φ iso η stage]
  exact net φ iso D η xs P M.price preserve a b L T

include stage preserve in
theorem lab_bill {J : Type} [Fintype J] (u : J → K) :
    (⨆ n, bill M.price (fun _ => a) (fun _ => b) (φ ∘ u) (fun _ => (Lab.level M i).val) n) =
    (⨆ n, bill P (fun _ => a) (fun _ => b) u (fun _ => η.val) n) := by
  rw [← stage]
  exact iSup_congr fun n => transport_bill P M.price _ _ u (fun _ => η.val) n φ preserve

end FLT215.PowerShear.Jet.Transfer

#print axioms FLT215.PowerShear.Jet.Transfer.int_level
#print axioms FLT215.PowerShear.Jet.Transfer.image_residue
#print axioms FLT215.PowerShear.Jet.Transfer.lab_residues
#print axioms FLT215.PowerShear.Jet.Transfer.lab_net
#print axioms FLT215.PowerShear.Jet.Transfer.lab_bill
