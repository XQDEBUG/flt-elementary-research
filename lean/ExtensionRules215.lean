import Extension215
import Types215
import Trivial215
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Direct

/-! Finite sites. A multiplicative coordinate extension determines its own
absolute value. Pure integral contractions cost nothing, by counting the
local histograms in a high power. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Extension
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice
open scoped Classical

variable {S A K J X Y : Type} [Field A] [Field K] [Algebra K A]
  [Fintype S] [Nonempty S] [Fintype J] [Finite X] [Finite Y]
  {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}

local notation "width" => workingWidth W

structure Lift (R : Price W v) (b : Module.Basis J K A) where
  pos : 0 < width
  q : Obj A S →* ℝ
  cone : OrbitCone (gauge R.toFlexPrice width b) q
  old : ∀ {Z : Type} [Finite Z] (L : Layout S Z) (T : Z → K),
    scaleBot width (logBot (q (Raw.of L (algebraMap K A ∘ T)).obj)) = R.val L T

namespace Lift
variable {R : Price W v} {b : Module.Basis J K A} (D : Lift R b)

abbrev cost (L : Layout S X) (T : X → A) := D.q (Raw.of L T).obj

theorem nn (L : Layout S X) (T : X → A) : 0 ≤ D.cost L T :=
  OrbitCone.nonneg D.cone (gauge_nonneg R.toFlexPrice width b) _

theorem sum_le {I : Type} [Fintype I] (L : Layout S X) (T : I → X → A) :
    D.cost L (∑ i, T i) ≤ ∑ i, D.cost L (T i) := by
  apply OrbitCone.le_sum D.cone (x := (Raw.of L (∑ i, T i)).obj) (y := fun i => (Raw.of L (T i)).obj)
  intro t
  obtain ⟨@⟨Z,_,M,U⟩,rfl⟩ := t.exists_rep
  change coords R.toFlexPrice width b (L.prod M) (tmul (∑ i, T i) U) ≤
    ∑ i, coords R.toFlexPrice width b (L.prod M) (tmul (T i) U)
  rw [show tmul (∑ i, T i) U = ∑ i, tmul (T i) U by ext; simp [Finset.sum_mul]]
  exact coords_sum b R D.pos _ _

theorem contract {I : Type} [Fintype I] {L : Layout S X} {M : Layout S Y}
    (N : Layout S I) (f : Y × I → X) (hf : (M.prod N).Local L f)
    {T : X → A} {U : Y → A} (he : ∀ y, U y = ∑ i, T (f (y,i))) :
    D.cost M U ≤ D.cost L T := by
  apply OrbitCone.le D.cone (x := (Raw.of M U).obj) (y := (Raw.of L T).obj)
  intro t
  obtain ⟨@⟨Z,_,B,V⟩,rfl⟩ := t.exists_rep
  change coords R.toFlexPrice width b (M.prod B) (tmul U V) ≤
    coords R.toFlexPrice width b (L.prod B) (tmul T V)
  refine Finset.sum_le_sum fun j _ => ?_
  apply expBot_strictMono.monotone
  apply scaleBot_mono (inv_pos.mpr D.pos).le
  refine R.val_le_of_pull_contract N (fun z => (f (z.1.1,z.2),z.1.2)) (fun _ => 1)
    (fun s _ _ h => ⟨hf s ⟨h.1.1,h.2⟩,h.1.2⟩) (Layout.pure_const ..) (by simp) ?_
  intro y
  simp only [tmul_apply, he, Finset.sum_mul, map_sum, mul_one]

abbrev unitCost (c : A) := D.cost (Layout.subsingle S Unit) (fun _ => c)

theorem cost_zero (L : Layout S X) : D.cost L 0 = 0 := by
  have h := D.old L (0 : X → K)
  rw [R.val_zero,scaleBot_eq_bot,logBot_eq_bot] at h
  have hz : algebraMap K A ∘ (0 : X → K) = 0 := funext (fun _ => map_zero _)
  rw [hz] at h
  exact h

theorem cost_smul (L : Layout S X) (c : A) (T : X → A) :
    D.cost L (c • T) = D.unitCost c * D.cost L T := by
  unfold unitCost cost
  rw [← map_mul, ← Raw.prod_obj]
  exact congrArg D.q (Raw.obj_eq.mpr (.inl ⟨(Equiv.uniqueProd X Unit).symm,
    fun _ _ _ h => ⟨trivial,h⟩,fun _ => rfl⟩))

def scalar : A →*₀ ℝ where
  toFun := D.unitCost
  map_zero' := D.cost_zero (Layout.subsingle S Unit)
  map_one' := map_one D.q
  map_mul' c d := D.cost_smul (Layout.subsingle S Unit) c (fun _ => d)

theorem scalar_nn (c : A) : 0 ≤ D.scalar c := D.nn _ _

theorem cost_eq_zero (L : Layout S X) (T : X → A) : D.cost L T = 0 ↔ T = 0 := by
  refine ⟨fun h => funext fun x => ?_,fun h => h ▸ D.cost_zero L⟩
  have e : D.scalar (T x) ≤ D.cost L T :=
    D.contract (L := L) (T := T) (M := Layout.subsingle S Unit) (Layout.subsingle S Unit)
      (fun _ => x) (Layout.local_const _ L x) (U := fun _ => T x) (by simp)
  exact (map_eq_zero D.scalar).mp (le_antisymm (e.trans_eq h)
    (D.scalar_nn _))

theorem old_cost (L : Layout S X) (T : X → K) :
    D.cost L (algebraMap K A ∘ T) = rate R.toFlexPrice width L T := by
  unfold rate cost
  rw [← D.old L T, scaleBot_scaleBot, inv_mul_cancel₀ D.pos.ne', scaleBot_one,
    expBot_logBot (D.nn _ _)]

theorem mask_le (L : Layout S X) {n : ℕ} (a : S × X → Fin (n+1)) :
    D.cost (L.pow n) (algebraMap K A ∘ Types.mask L a) ≤ 1 := by
  rw [D.old_cost]
  have h := R.val_pure_le_zero (Types.pure_mask (K := K) L a) (by
    intro x
    unfold Types.mask
    split <;> simp)
  unfold rate
  exact (expBot_strictMono.monotone (scaleBot_mono (inv_pos.mpr D.pos).le h)).trans_eq
    (by rw [scaleBot_zero,expBot_zero])

theorem pure_le {L : Layout S X} {T : X → A} (ht : L.Pure T)
    (hi : ∀ x, D.scalar (T x) ≤ 1) : D.cost L T ≤ 1 := by
  apply Types.remove_count (S × X)
  intro n
  letI := Fintype.ofFinite X
  have pow : D.cost (L.pow n) (tpow T n) = (D.cost L T)^n := by
    unfold cost
    rw [← map_pow, ← (Raw.of L T).power_obj]
  rw [← pow, Types.decomposition (K := K) L ht n, Nat.card_eq_fintype_card]
  refine (D.sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : S × X → Fin (n+1), (1 : ℝ) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [D.cost_smul]
      exact (mul_le_of_le_one_left (D.nn _ _)
        (Types.bounded_value L T D.scalar D.scalar_nn hi a)).trans (D.mask_le L a)
    _ = _ := by simp

theorem kernel {U : Type} [Fintype U] {L : Layout S U} {M : Layout S Y}
    {T : U → A} {V : Y → A} {f : U × Y → A} (hf : (L.prod M).Pure f)
    (hi : ∀ x, D.scalar (f x) ≤ 1) (h : ∀ y, V y = ∑ x, T x * f (x,y)) :
    D.cost M V ≤ D.cost L T := by
  have he : D.cost (L.prod (L.prod M)) (tmul T f) = D.cost L T * D.cost (L.prod M) f :=
    map_mul D.q (Raw.of L T).obj (Raw.of (L.prod M) f).obj
  refine (D.contract (L := L.prod (L.prod M)) L (fun z => (z.2,z.2,z.1))
    (fun _ _ _ e => ⟨e.2,e.2,e.1⟩) (T := tmul T f) h).trans ?_
  rw [he]
  exact mul_le_of_le_one_right (D.nn _ _) (D.pure_le hf hi)

theorem scalar_nat (n : ℕ) : D.scalar n ≤ 1 := by
  change D.cost _ (fun _ : Unit => (n : A)) ≤ 1
  have eq : (fun _ : Unit => (n : A)) = algebraMap K A ∘ (fun _ => (n : K)) := by
    ext
    simp
  rw [eq, D.old_cost, rate, R.val_const]
  have h : v (n : K) ≤ 1 := R.ultra.apply_natCast_le_one (by simp) (map_one v)
  have h' := logBot_mono (v.nonneg _) h
  rw [logBot_one] at h'
  exact (expBot_strictMono.monotone (scaleBot_mono (inv_pos.mpr D.pos).le h')).trans_eq
    (by rw [scaleBot_zero,expBot_zero])

theorem scalar_sum {I : Type} [Fintype I] (f : I → A) :
    D.scalar (∑ i, f i) ≤ ∑ i, D.scalar (f i) := by
  have h := D.sum_le (Layout.subsingle S Unit) (fun i _ => f i)
  rw [show (∑ i, (fun _ : Unit => f i)) = (fun _ => ∑ i, f i) by ext; simp] at h
  exact h

theorem scalar_ultra : IsNonarchimedean D.scalar := by
  intro x y
  let m := max (D.scalar x) (D.scalar y)
  have hx : D.scalar x ≤ m := le_max_left ..
  have hy : D.scalar y ≤ m := le_max_right ..
  have hm := (D.scalar_nn x).trans hx
  refine Flat.Profile.le_of_slow Unit hm zero_le_one fun n => ?_
  rw [one_mul,rpow_bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_unit,pow_one,
    ← map_pow,add_pow,← Fin.sum_univ_eq_sum_range]
  refine (D.scalar_sum _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (n+1), m^n := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_mul,map_mul,map_pow,map_pow]
      refine (mul_le_of_le_one_right (mul_nonneg (pow_nonneg (D.scalar_nn _) _)
        (pow_nonneg (D.scalar_nn _) _)) (D.scalar_nat _)).trans ?_
      refine (mul_le_mul (pow_le_pow_left₀ (D.scalar_nn _) hx _)
        (pow_le_pow_left₀ (D.scalar_nn _) hy _) (pow_nonneg (D.scalar_nn _) _)
        (pow_nonneg hm _)).trans_eq ?_
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

theorem ultra_pow : IsNonarchimedean (fun x => D.scalar x ^ width) := by
  intro x y
  rw [← Real.rpow_max (D.scalar_nn _) (D.scalar_nn _) D.pos.le]
  exact Real.rpow_le_rpow (D.scalar_nn _) (D.scalar_ultra x y) D.pos.le

def av : AbsoluteValue A ℝ where
  toFun x := D.scalar x ^ width
  map_mul' x y := by rw [map_mul, Real.mul_rpow (D.scalar_nn _) (D.scalar_nn _)]
  nonneg' x := Real.rpow_nonneg (D.scalar_nn _) _
  eq_zero' x := (Real.rpow_eq_zero (D.scalar_nn _) D.pos.ne').trans (map_eq_zero D.scalar)
  add_le' _ _ := D.ultra_pow.add_le (fun _ => Real.rpow_nonneg (D.scalar_nn _) _)

theorem av_log (x : A) : logBot (D.av x) = scaleBot width (logBot (D.scalar x)) := by
  change logBot (D.scalar x ^ width) = _
  rcases (D.scalar_nn x).eq_or_lt with h|h
  · rw [← h,Real.zero_rpow D.pos.ne',logBot_zero,scaleBot_bot]
  rw [logBot_of_ne_zero (Real.rpow_pos_of_pos h _).ne', logBot_of_ne_zero h.ne',
    Real.log_rpow h,scaleBot_coe]

theorem av_base (x : K) : D.av (algebraMap K A x) = v x := by
  have h := D.old (Layout.subsingle S Unit) (fun _ => x)
  rw [R.val_const] at h
  have e := D.av_log (algebraMap K A x)
  refine (expBot_logBot (D.av.nonneg _)).symm.trans ?_
  rw [e,show scaleBot width (logBot (D.scalar (algebraMap K A x))) = logBot (v x) from h,
    expBot_logBot (v.nonneg _)]

def flex : FlexPrice S D.av where
  val L T := scaleBot width (logBot (D.cost L T))
  ultra := D.ultra_pow
  val_eq_bot := by intros; rw [scaleBot_eq_bot,logBot_eq_bot,D.cost_eq_zero]
  val_tmul L M T U := by
    rw [show D.cost (L.prod M) (tmul T U) = D.cost L T * D.cost M U from
      map_mul D.q (Raw.of L T).obj (Raw.of M U).obj,logBot_mul,scaleBot_add]
  val_smul L c T := by rw [D.cost_smul,logBot_mul,scaleBot_add,D.av_log]; rfl
  mono_kernel hf hi h := by
    refine scaleBot_mono D.pos.le (logBot_mono (D.nn ..) (D.kernel hf ?_ h))
    intro i
    refine (Real.rpow_le_rpow_iff (D.scalar_nn _) zero_le_one D.pos).mp ?_
    rw [Real.one_rpow]
    exact hi i

theorem rate_flex (L : Layout S X) (T : X → A) :
    expBot (scaleBot width⁻¹ (D.flex.val L T)) = D.cost L T := by
  change expBot (scaleBot width⁻¹ (scaleBot width (logBot (D.cost L T)))) = _
  rw [scaleBot_scaleBot, inv_mul_cancel₀ D.pos.ne', scaleBot_one, expBot_logBot (D.nn L T)]

theorem global_fold : D.flex.Fold Finset.univ width := by
  intro Z I _ _ L _ T
  rw [← scaleBot_le_scaleBot (inv_pos.mpr D.pos), ← expBot_le_expBot,
    expBot_soft D.pos.ne', D.rate_flex]
  simp_rw [D.rate_flex]
  exact D.sum_le L T

theorem shared_price {s : Finset S} (hs : s.Nonempty) (I : Type) [Fintype I] [Nonempty I] :
    D.flex.val (Layout.shared (Subtype.val : s → S) I) (shared s I A) =
      ↑(W s * Real.log (Fintype.card I)) := by
  letI : Nonempty s := hs.to_subtype
  have h : algebraMap K A ∘ shared s I K = shared s I A := by
    funext x
    by_cases h : ∀ i j, x i = x j <;> simp [shared, h]
  have e : Finset.univ.image (Subtype.val : s → S) = s := by
    ext i
    simp
  rw [← h]
  exact (D.old _ _).trans (by rw [R.val_shared, e, Nat.card_eq_fintype_card])

theorem fold {s : Finset S} (hs : s.Nonempty) : D.flex.Fold s (W s) := by
  have full := FlexPrice.Fold.crude D.global_fold D.pos.le
  obtain ⟨c,hc,h⟩ := full
  have crude : D.flex.Crude s := by
    refine ⟨c,hc,?_⟩
    intro Z I _ _ L _ T b hb
    exact h (fun _ _ => Finset.mem_univ _) T hb
  intro Z I _ _ L hL T
  exact FlexPrice.Crude.fold_of_shared crude hs (R.width_nonneg _ hs)
    (fun J _ _ => (D.shared_price hs J).le) hL T

def price : Price W D.av where
  toFlexPrice := D.flex
  width_nonneg := R.width_nonneg
  width_singleton := R.width_singleton
  direct hs hL hb := le_antisymm (D.fold hs hL _)
    (D.flex.le_block_of_shared hs (R.width_nonneg _ hs)
      (fun I _ _ => (D.shared_price hs I).ge) hL hb)

end Lift

/-- The extension selects a modulus on A. Identifying it with a prescribed
extension of v is a separate question. The layout set is finite here. -/
theorem finite_extension (R : Price W v) (b : Module.Basis J K A)
    (j₀ : J) (hj : b j₀ = 1) :
    ∃ av : AbsoluteValue A ℝ, (∀ x : K, av (algebraMap K A x) = v x) ∧
    ∃ Q : Price W av, ∀ {Z : Type} [Finite Z] (L : Layout S Z) (T : Z → K),
      Q.val L (algebraMap K A ∘ T) = R.val L T := by
  have hW := workingWidth_pos R
  obtain ⟨q,hq,_,ho⟩ := simultaneous_old b R hW j₀ hj
  let D : Lift R b := ⟨hW,q,hq,ho⟩
  exact ⟨D.av,D.av_base,D.price,fun L T => D.old L T⟩

/-- The same extension works for every old table at the prescribed place. -/
theorem finite_prescribed [FiniteDimensional K A] [IsGalois K A] (R : Price W v)
    (p : AbsoluteValue A ℝ) (hp : IsNonarchimedean p)
    (ep : ∀ x : K, p (algebraMap K A x) = v x) :
    ∃ Q : Price W p, ∀ {Z : Type} [Finite Z] (L : Layout S Z) (T : Z → K),
      Q.val L (algebraMap K A ∘ T) = R.val L T := by
  obtain ⟨b,j,hj⟩ := Align.basis_one K A
  obtain ⟨q,eq,P,old⟩ := finite_extension R b j hj
  exact Align.prescribed_all R hp ep P eq old

end FLT215.Extension

#print axioms FLT215.Extension.Lift.sum_le
#print axioms FLT215.Extension.Lift.cost_eq_zero
#print axioms FLT215.Extension.Lift.pure_le
#print axioms FLT215.Extension.Lift.kernel
#print axioms FLT215.Extension.Lift.shared_price
#print axioms FLT215.Extension.finite_extension
#print axioms FLT215.Extension.finite_prescribed
