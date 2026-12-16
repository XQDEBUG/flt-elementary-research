import Scales215

/-! Compactness of bounded-length mixtures for any pointwise limit rule.
All later tests use a single choice of limiting weights and points. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Mixture
open Filter Topology
open scoped Classical

variable {Ω I : Type*} {m : ℕ}

private theorem pad (P : Mixture Ω m) :
    ∃ (w : Fin m → ℝ) (p : Fin m → Ω), (∀ d, 0 ≤ w d) ∧ (∑ d, w d = 1) ∧
      ∀ f : Ω → ℝ, P.mean f = ∑ d, w d * f (p d) := by
  have hn : 0 < P.n := by
    by_contra! hz
    have h : IsEmpty (Fin P.n) := ⟨fun i => (Nat.not_lt_of_ge hz) (Nat.zero_le _ |>.trans_lt i.isLt)⟩
    simpa using P.total
  let w (d : Fin m) := if h : d.val < P.n then P.weight ⟨d.val,h⟩ else 0
  let p (d : Fin m) := if h : d.val < P.n then P.point ⟨d.val,h⟩ else P.point ⟨0,hn⟩
  have he (f : Ω → ℝ) : P.mean f = ∑ d, w d * f (p d) := by
    refine Fintype.sum_of_injective _ (Fin.castLE_injective P.size) _ _ ?_ ?_
    · intro d hd
      have h : ¬ d.val < P.n := fun h => hd ⟨⟨d.val,h⟩,rfl⟩
      simp [w,h]
    · intro i
      simp [w,p,i.isLt]
  refine ⟨w,p,fun d => ?_,?_,he⟩
  · unfold w
    split
    · exact (P.pos _).le
    · exact le_rfl
  · simpa only [mean,mul_one,P.total] using (he (fun _ => 1)).symm

private theorem trim (w : Fin m → ℝ) (p : Fin m → Ω) (hw : ∀ d, 0 ≤ w d)
    (ht : ∑ d, w d = 1) :
    ∃ P : Mixture Ω m, ∀ f : Ω → ℝ, P.mean f = ∑ d, w d * f (p d) := by
  let D := {d : Fin m // 0 < w d}
  let e := (Fintype.equivFin D).symm
  have hs : Fintype.card D ≤ m := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (fun d : D => d.val)
      Subtype.val_injective
  have he (g : Fin m → ℝ) : (∑ i, w (e i).val * g (e i).val) = ∑ d, w d * g d := by
    refine (e.sum_comp (fun d : D => w d.val * g d.val)).trans ?_
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
    intro d hd
    have h : ¬ 0 < w d := fun h => hd ⟨⟨d,h⟩,rfl⟩
    rw [(hw d).antisymm (le_of_not_gt h) |>.symm,zero_mul]
  refine ⟨⟨_,hs,fun i => w (e i).val,fun i => (e i).property,?_,fun i => p (e i).val⟩,
    fun f => he (f ∘ p)⟩
  simpa only [mul_one,ht] using he (fun _ => 1)

/-- A test may depend on the running precision. It suffices that it
converges along every converging family of points on the chosen filter. -/
theorem compact (u : Ultrafilter I) (R : (I → Ω) → Ω → Prop)
    (limit : ∀ p, ∃ q, R p q) (P : I → Mixture Ω m) :
    ∃ Q : Mixture Ω m, ∀ (f : I → Ω → ℝ) (g : Ω → ℝ),
      (∀ p q, R p q → Tendsto (fun i => f i (p i)) u (𝓝 (g q))) →
      Tendsto (fun i => (P i).mean (f i)) u (𝓝 (Q.mean g)) := by
  choose w p hn ht he using fun i => pad (P i)
  have weight (d : Fin m) : ∃ a : ℝ, 0 ≤ a ∧ Tendsto (fun i => w i d) u (𝓝 a) := by
    have hb : ∀ᶠ i in u, w i d ∈ Set.Icc (0 : ℝ) 1 := by
      refine .of_forall fun i => ⟨hn i d,?_⟩
      exact (Finset.single_le_sum (f := w i) (fun j _ => hn i j)
        (Finset.mem_univ d)).trans_eq (ht i)
    obtain ⟨a,ha,hu⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map (fun i => w i d))
      (le_principal_iff.mpr hb)
    exact ⟨a,ha.1,hu⟩
  choose a ha hw using weight
  choose q hq using fun d => limit (fun i => p i d)
  have total : ∑ d, a d = 1 := by
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum Finset.univ
      (fun d _ => hw d)) tendsto_const_nhds (.of_forall ht)
  obtain ⟨Q,hQ⟩ := trim a q ha total
  refine ⟨Q,fun f g h => ?_⟩
  rw [hQ]
  exact (tendsto_finsetSum Finset.univ (fun d _ => (hw d).mul
    (h (fun i => p i d) (q d) (hq d)))).congr' (.of_forall fun i => (he i (f i)).symm)

end FLT215.Mixture

#print axioms FLT215.Mixture.compact
