import PolynomialPrice215

/-! One evaluation filter for all constant and polynomial tables, including
the tables added after a finite comparison has been chosen. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.GridFinite
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology Set
open scoped Classical

structure Entry (A : Type) [Field A] (r : ℕ) where
  X : Type
  [finite : Finite X]
  L : Layout Plane X
  F : X → Poly A r
  D : ℕ
  nonzero : F ≠ 0
  degree : Degree F D

attribute [instance] Entry.finite

variable {A : Type} [Field A] {v : AbsoluteValue A ℝ} {r : ℕ}

namespace Entry
variable (B : Entry A r)

def sites := insert (0 : Plane) B.L.finite_supp.toFinset
theorem nonempty : B.sites.Nonempty := Finset.insert_nonempty ..
theorem cover : B.L.supp ⊆ B.sites := fun _ h =>
  Finset.mem_insert_of_mem (B.L.finite_supp.mem_toFinset.mpr h)

def price (P : PlanePrice v) := polynomialPrice P.toFlexPrice B.L B.F B.D
def atPoint (P : PlanePrice v) (x : Fin r → A) := P.real B.L (MvPolynomial.eval x ∘ B.F)

def Near (P : PlanePrice v) (w : Fin r → ℝ) (ε : ℝ) (x : Fin r → A) :=
  MvPolynomial.eval x ∘ B.F ≠ 0 ∧ dist (B.atPoint P x) (B.price P w) < ε

variable [IsAlgClosed A] (P : PlanePrice v) (hv : v.IsNontrivial)

include hv in
theorem continuous : Continuous (B.price P) :=
  (polynomial_spec P hv B.nonempty B.cover B.nonzero B.degree).1

include hv in
theorem near_list {I : Type} [Finite I] (E : I → Entry A r) (w : Fin r → ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∃ x, ∀ i, (E i).Near P w ε x := by
  let _ := infinite_residue P.ultra
  have h : ∀ᶠ z in 𝓝 w, ∀ i, dist ((E i).price P z) ((E i).price P w) < ε/2 :=
    eventually_all.mpr fun i => (Metric.tendsto_nhds.mp ((E i).continuous P hv).continuousAt)
      (ε/2) (by positivity)
  obtain ⟨z,⟨b,hb,rfl⟩,hz⟩ := ((mem_closure_iff_frequently.mp (attainable_dense hv r w)).and_eventually h).exists
  obtain ⟨u,hu,good⟩ := simultaneous P (Y := fun i => (E i).X) (fun i => (E i).L)
    (fun i => (E i).sites) (fun i => (E i).F) (fun i => (E i).D) (fun _ => b)
    (fun i => (E i).nonempty) (fun i => (E i).cover) (fun i => (E i).nonzero)
    (fun i => (E i).degree) (fun _ => hb) (show 0 < ε/4 by positivity)
  refine ⟨fun j => b j * u j,fun i => ⟨(good i).1,?_⟩⟩
  have he : (E i).price P (weight v b) = center P.toFlexPrice (E i).L (E i).F b :=
    (polynomial_spec P hv (E i).nonempty (E i).cover (E i).nonzero (E i).degree).2.2.2 b hb
  have upper : P.real (E i).L (value (E i).F b u) ≤ center P.toFlexPrice (E i).L (E i).F b :=
    le_csSup (readings_bounded P (E i).nonempty (E i).cover (E i).degree hb) ⟨u,hu,(good i).1,rfl⟩
  refine (dist_triangle _ ((E i).price P (weight v b)) _).trans_lt ?_
  have le : dist ((E i).atPoint P (fun j => b j * u j)) ((E i).price P (weight v b)) ≤ ε/2 := by
    rw [he,Real.dist_eq,abs_le]
    change -(ε/2) ≤ P.real (E i).L (value (E i).F b u) - center P.toFlexPrice (E i).L (E i).F b ∧
      P.real (E i).L (value (E i).F b u) - center P.toFlexPrice (E i).L (E i).F b ≤ ε/2
    constructor <;> linarith only [(good i).2,upper,hε]
  exact (add_lt_add_of_le_of_lt le (hz i)).trans_eq (add_halves ε)

include hv in
theorem near_finset (E : Finset (Entry A r)) (w : Fin r → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, ∀ B ∈ E, B.Near P w ε x := by
  let e := (Fintype.equivFin E).symm
  obtain ⟨x,hx⟩ := near_list P hv (fun i => (e i).val) w hε
  refine ⟨x,fun B hB => ?_⟩
  obtain ⟨i,hi⟩ := e.surjective ⟨B,hB⟩
  simpa only [hi] using hx i

include hv in
theorem joint_evaluation (w : Fin r → ℝ) :
    ∃ u : Ultrafilter (Fin r → A), ∀ B : Entry A r,
      (∀ᶠ x in u, MvPolynomial.eval x ∘ B.F ≠ 0) ∧ Tendsto (B.atPoint P) u (𝓝 (B.price P w)) := by
  let I := Finset (Entry A r) × ℕ
  let l := Ultrafilter.of (atTop : Filter I)
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  choose x hx using fun i : I => near_finset P hv i.1 w (show 0 < ε i.2 by unfold ε; positivity)
  refine ⟨l.map x,fun B => ?_⟩
  have hg : ∀ᶠ i in (l : Filter I), B.Near P w (ε i.2) (x i) := by
    filter_upwards [(eventually_ge_atTop (({B},0) : I)).filter_mono (Ultrafilter.of_le atTop)] with i hi
    exact hx i B (hi.1 (Finset.mem_singleton_self _))
  have hs : Tendsto (fun i : I => i.2) l atTop := tendsto_atTop.2 fun n =>
    ((eventually_ge_atTop ((∅,n) : I)).filter_mono (Ultrafilter.of_le atTop)).mono fun _ hi => hi.2
  have ht : Tendsto (fun i : I => ε i.2) l (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hs
  refine ⟨?_,Metric.tendsto_nhds.mpr (fun δ hδ => ?_)⟩
  · exact eventually_map.mpr (hg.mono fun i hi => hi.1)
  · exact eventually_map.mpr ((hg.and (ht.eventually_lt_const hδ)).mono fun i hi => hi.1.2.trans hi.2)

end Entry
end FLT215.Tables.GridFinite

#print axioms FLT215.Tables.GridFinite.Entry.continuous
#print axioms FLT215.Tables.GridFinite.Entry.near_list
#print axioms FLT215.Tables.GridFinite.Entry.near_finset
#print axioms FLT215.Tables.GridFinite.Entry.joint_evaluation
