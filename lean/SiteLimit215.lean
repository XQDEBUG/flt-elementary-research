import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Limit
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft

/-! A finite-site price can be pulled back by a retraction. Its width may
change away from the retained sites, so the limit uses eventual equality
of widths on each fixed finite set. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Extension.Sites
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor Filter Topology
open scoped Classical

variable {K S B I : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}

def pull [DecidableEq S] (R : Price W v) (f : B → S) : Price (fun s => W (s.image f)) v where
  val L T := R.val (L.map f) T
  ultra := R.ultra
  val_eq_bot := R.val_eq_bot
  val_tmul L M T U := by rw [Layout.map_prod, R.val_tmul]
  val_smul L c T := R.val_smul ..
  mono_kernel hf hi h := R.mono_kernel (by rw [← Layout.map_prod]; exact hf.map f) hi h
  width_nonneg _ hs := R.width_nonneg _ (hs.image f)
  width_singleton a := by rw [Finset.image_singleton, R.width_singleton]
  direct := by
    intro X J _ _ s L T hs hL hT
    refine R.direct (hs.image f) ?_ ?_
    · rw [Layout.supp_map]
      exact fun _ ⟨a, ha, e⟩ => Finset.mem_image.mpr ⟨a, hL ha, e⟩
    · intro b hb i j x y h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
      exact hT a ha i j x y (h a rfl)

theorem varying_limit [Nonempty S] (u : Ultrafilter I) {width : I → Finset S → ℝ}
    (P : ∀ i, Price (width i) v) (stable : ∀ s, ∀ᶠ i in u, width i s = W s) :
    ∃ Q : Price W v, ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → K),
      Tendsto (fun i => (P i).val L T) u (𝓝 (Q.val L T)) := by
  let p {X : Type} [Finite X] (L : Layout S X) (T : X → K) :=
    limUnder u fun i => (P i).val L T
  have hp {X : Type} [Finite X] (L : Layout S X) (T : X → K) :
      Tendsto (fun i => (P i).val L T) u (𝓝 (p L T)) := by
    apply tendsto_nhds_limUnder
    let s := insert (Classical.arbitrary S) L.finite_supp.toFinset
    have hs : s.Nonempty := Finset.insert_nonempty ..
    have hL : L.supp ⊆ s := by simp [s]
    obtain ⟨b, hb⟩ := (Set.finite_range (fun x => logBot (v (T x)))).bddAbove
    let B := b + ↑(W s * Real.log (Nat.card X))
    let g i := (P i).val L T
    have he : ∀ᶠ i in u, g i ∈ Set.Icc ⊥ B := by
      filter_upwards [stable s] with i hi
      refine ⟨bot_le, ?_⟩
      unfold B
      rw [← hi]
      exact (P i).val_le_of_entry_le hs hL (fun x => hb ⟨x, rfl⟩)
    obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map g)
      (le_principal_iff.mpr he)
    exact ⟨a, ha⟩
  have model : Price.Model (F := fun _ : I => K) (u : Filter I) (fun _ => @id K) :=
    ⟨.of_forall fun _ => rfl, .of_forall fun _ => rfl,
      fun _ _ => .of_forall fun _ => rfl, fun _ _ => .of_forall fun _ => rfl⟩
  have tr : Price.Tracks (F := fun _ : I => K) (u : Filter I) (fun _ => @id K) (fun _ => v) v :=
    fun _ => .of_forall fun _ => rfl
  have nn (s : Finset S) (hs : s.Nonempty) : 0 ≤ W s := by
    obtain ⟨i, hi⟩ := (stable s).exists
    exact ((P i).width_nonneg s hs).trans_eq hi
  refine ⟨{ toFlexPrice := model.flexPrice tr (fun i => (P i).toFlexPrice) p hp
            width_nonneg := nn
            width_singleton := ?_
            direct := ?_ }, hp⟩
  · intro a
    obtain ⟨i, hi⟩ := (stable {a}).exists
    exact hi.symm.trans ((P i).width_singleton a)
  · intro X J _ _ s L T hs hL hT
    have hc := continuous_soft (I := J) (nn s hs)
    refine tendsto_nhds_unique_of_eventuallyEq (hp L (∑ j, T j))
      ((hc.tendsto _).comp (tendsto_pi_nhds.mpr fun j => hp L (T j))) ?_
    filter_upwards [stable s] with i hi
    exact ((P i).direct hs hL hT).trans (by rw [hi]; rfl)

variable [Nonempty S]

def carrier (s : Finset S) := insert (Classical.arbitrary S) s

instance (s : Finset S) : Nonempty (carrier s) :=
  (Finset.insert_nonempty _ s).to_subtype

def project (s : Finset S) (x : S) : carrier s :=
  if h : x ∈ carrier s then ⟨x,h⟩ else Classical.arbitrary _

theorem fixed (s : Finset S) {x : S} (hx : x ∈ s) : (project s x : S) = x := by
  rw [project, dite_eq_left (show x ∈ carrier s from Finset.mem_insert_of_mem hx)]

theorem widths (t : Finset S) : ∀ᶠ s in (Ultrafilter.of (atTop : Filter (Finset S))),
    (t.image (project s)).image Subtype.val = t := by
  filter_upwards [(eventually_ge_atTop t).filter_mono (Ultrafilter.of_le atTop)] with s hs
  rw [Finset.image_image]
  exact (Finset.image_congr (g := id) (fun x hx => fixed s (hs hx))).trans Finset.image_id

theorem layouts {X : Type} [Finite X] (L : Layout S X) :
    ∀ᶠ s in (Ultrafilter.of (atTop : Filter (Finset S))),
      (L.map (project s)).map Subtype.val = L := by
  filter_upwards [(eventually_ge_atTop L.finite_supp.toFinset).filter_mono
    (Ultrafilter.of_le atTop)] with s hs
  rw [← Layout.map_comp]
  exact (L.map_congr (g := id) (fun x hx => fixed s (hs (by simpa using hx)))).trans L.map_id

end FLT215.Extension.Sites

#print axioms FLT215.Extension.Sites.pull
#print axioms FLT215.Extension.Sites.varying_limit
#print axioms FLT215.Extension.Sites.widths
#print axioms FLT215.Extension.Sites.layouts
