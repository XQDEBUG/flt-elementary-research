import FloorCopy215
import WindowPassage215

/-! A finite group of new record labels has a movement bound independent
of the positions of the retained tensor. It need only be readable at the
anchor on the support of that tensor. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.FloorCopy
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {K X E : Type} [Field K] {v : AbsoluteValue K ℝ} (P : PlanePrice v)
  [Finite X] [Finite E] (M : Layout Plane E) (a : Plane)

theorem collapsed : M.map (fun _ => a) = Layout.atom a E := by
  ext s x y
  constructor
  · intro h hs
    subst s
    exact M.separate (fun i => h i rfl)
  · intro h i hi
    have hxy : x = y := h hi.symm
    exact hxy ▸ M.refl i x

theorem copy_budget : ∃ c : ℝ, ∀ (L : Layout Plane X) (T : X → K) (f : X → E),
    a ∈ visible L T f → |P.real (L.prod M) (tagged T f) - P.real L T| ≤ c := by
  obtain ⟨d,hd⟩ := (M.finite_supp.image (fun i => Flat.width {i,a})).bddAbove
  refine ⟨max 0 d * Real.log (Nat.card (X × E)),?_⟩
  intro L T f hf
  let N := (L.map (Sum.inl : Plane → Plane ⊕ Plane)).prod (M.map Sum.inr)
  let g : Plane ⊕ Plane → Plane := Sum.elim id id
  let h : Plane ⊕ Plane → Plane := Sum.elim id (fun _ => a)
  have hm (i) (hi : i ∈ N.supp) : Flat.width {g i,h i} ≤ max 0 d := by
    rcases (Layout.supp_prod _ _ hi) with hl|hr
    · rw [Layout.supp_map] at hl
      obtain ⟨z,_,rfl⟩ := hl
      simp only [g,h,Sum.elim_inl,id_eq,Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
        P.width_singleton]
      exact le_max_left _ _
    · rw [Layout.supp_map] at hr
      obtain ⟨z,hz,rfl⟩ := hr
      exact (hd (Set.mem_image_of_mem _ hz)).trans (le_max_right _ _)
  have hg : N.map g = L.prod M := by
    unfold N
    rw [Layout.map_prod,← Layout.map_comp,← Layout.map_comp,show g ∘ Sum.inl = id from rfl,
      show g ∘ Sum.inr = id from rfl,Layout.map_id,Layout.map_id]
  have hh : N.map h = L.prod (Layout.atom a E) := by
    unfold N
    rw [Layout.map_prod,← Layout.map_comp,← Layout.map_comp,show h ∘ Sum.inl = id from rfl,
      show h ∘ Sum.inr = fun _ => a from rfl,Layout.map_id,collapsed]
  have htag : P.real (L.prod (Layout.atom a E)) (tagged T f) = P.real L T := by
    unfold FlexPrice.real
    rw [le_antisymm (copy_at P L T f hf) (erase P L T f a)]
  have hmove := P.move_le N (tagged T f) g h hm
  rwa [hg,hh,htag] at hmove

end FLT215.FloorCopy

#print axioms FLT215.FloorCopy.collapsed
#print axioms FLT215.FloorCopy.copy_budget
