import LabTransport215
import WindowReadings215

/-! Compute the source from the raw signals in the lab itself. The price
does not depend on which earlier, finite chart section was used. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Windows
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.Beal
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window Tables.GridFinite.Entry
open Tables.GridFinite.Precision PowerShear PowerShear.Rectangle Jet.Transfer Filter Topology
open scoped Classical NumberField

variable {A : Type} [Field A] {ζ : A} {M : ℕ} [NeZero M] {E : Letters ζ M}
  {K : Type} [Field K] [NumberField K] [Algebra K A]
  {I T : Type} [Fintype I] [Finite T] {W : RearWord} {U : I → Type} [∀ i, Fintype (U i)]
  (D : Windows K E W T U) {v : AbsoluteValue A ℝ} {P : PlanePrice v} [IsAlgClosed A]
  {r : ℕ} (ι : Fin (width I) ↪ Fin r) {w : Fin r → ℝ}
  (Q : RationalPrice P w) (B : RationalPrice P (w ∘ ι)) (hv : v.IsNontrivial)
  (hw : ∀ i : I, (privateVars i).Strict (D.formal i) (w ∘ ι))
  {η : integers Q.price.ultra} {F : SectionData η}
  (h : (D.batch ι Q B hv hw).Covered F)
  {d : ℕ} {O J : Type} [Fintype O] [Fintype J]
  (S : LabelAction.Sites (D.action d) O J) (a b : Plane)
  {H : Type} [Field H] [CharZero H] {p : Nat.Primes}
  (N : LocalModel H p) (k : LocalModel.ι H) (φ : RatField A r →+* H)
  (iso : ∀ x, N.av (φ x) = Q.av x)
  (preserve : ∀ {X : Type} [Finite X] (L : Layout Plane X) (f : X → RatField A r),
    N.price.real L (φ ∘ f) = Q.price.real L f)
  (stage : φ η.val = (Lab.level N k).val)

def contained : Prop :=
  ∀ j, φ ((D.batch ι Q B hv hw).value j) ∈ N.S k

theorem raw_in_lab (hc : D.contained ι Q B hv hw N k φ) (y : D.all.Inputs) (i : I) :
    φ (D.rawEntry ι (w := w) i y) ∈ N.S k := by
  let R := (N.S k).comap φ
  have hs : (D.batch ι Q B hv hw).value ⟨0,(W.input D.copies y,i)⟩ ∈ R := hc _
  have hd : (D.batch ι Q B hv hw).value ⟨1,i⟩ ∈ R := hc _
  have hl (x : E.Word) : (D.batch ι Q B hv hw).value ⟨2,x⟩ ∈ R := hc _
  have hf (j : Fin 3) : (D.batch ι Q B hv hw).value ⟨3,(i,j)⟩ ∈ R := hc _
  change D.rawEntry ι (w := w) i y ∈ R
  simp only [rawEntry,liftValue,entry,map_mul,map_add,map_sum]
  exact R.add_mem (R.add_mem (R.mul_mem (hf 0) hs)
    (R.mul_mem (R.mul_mem (hf 2) hd) (R.sum_mem fun j _ => hl (D.upper y i j))))
    (R.mul_mem (hf 1) (hl (D.base y i)))

def labSources : Jet.Queries N.ultra D.all.Inputs where
  I := I
  col i := ⟨φ (D.scalar ι (w := w) i),(D.local_entry ι Q B hv hw i).1.trans_eq (iso _).symm,
    (iso _).trans_lt (D.local_entry ι Q B hv hw i).2.1,
    fun y => Lab.rep N k (N.red k (φ (D.rawEntry ι (w := w) i y)))⟩

local notation "Req" => Jet.Request N.ultra D.all.Inputs

def labNet (xs : List Req) (R : ℝ) :=
  (D.labSources ι Q B hv hw N k φ iso).net (Lab.level N k) N.price a b (S.actual R)
    (fun z y => φ (D.seed ι (w := w) d z y)) xs -
    (⨆ n, bill N.price (fun _ => a) (fun _ => b) (φ ∘ D.scalar ι (w := w))
      (fun _ => (Lab.level N k).val) n) - R * D.all.rate

include preserve stage in
theorem labNet_eq (hc : D.contained ι Q B hv hw N k φ)
    (xs : List (Jet.Request Q.price.ultra D.all.Inputs)) :
    D.labNet ι Q B hv hw S a b N k φ iso (xs.map (req φ iso N.ultra)) =
      D.batchNet ι Q B hv hw h S a b xs := by
  funext R
  unfold labNet batchNet
  rw [lab_bill N k φ η stage Q.price preserve a b]
  have h₁ := lab_net N k φ iso η stage (D.sources ι Q B hv hw h)
    (fun y i => D.localLift ι Q B hv hw i y) (D.raw_in_lab ι Q B hv hw N k φ hc)
    (fun y i => F.right (D.residue ι Q B hv hw h i y)) Q.price preserve a b (S.actual R)
    (D.seed ι (w := w) d) (D.seed_ne ι) xs
  exact congrArg (fun x => x - _ - R * D.all.rate) h₁

local notation "net" => D.labNet ι Q B hv hw S a b N k φ iso

theorem lab_paths {z : ℝ} (hz : Tendsto (net []) atTop (𝓝 z)) (xs : List Req) :
    Tendsto (net xs) atTop (𝓝 (limUnder atTop (net xs))) := by
  let src := D.labSources ι Q B hv hw N k φ iso
  let L := ((D.action d).labelled S.positions).layout
  let G := (D.test d S.positions).path
  let T₀ := fun t y => φ (D.seed ι (w := w) d t y)
  let path := fun (ys : List Req) => (src.extend ys).path N.price a b L T₀ (Lab.level N k)
    G.fixed G.drift D.all.rate
  let Z := ⨆ n, bill N.price (fun _ => a) (fun _ => b) (φ ∘ D.scalar ι (w := w))
    (fun _ => (Lab.level N k).val) n
  let fee := fun ys : List Req => Jet.Queries.charge (Lab.level N k) N.price a b ys + Z
  have hp (ys : List Req) (R : ℝ) : net ys R = path ys R - fee ys := by
    have hh : S.actual R = L.map (G.fixed + R • G.drift) := (S.exact_layout 0 (D.zero_row d) R).symm
    unfold labNet Jet.Queries.net
    rw [hh]
    change _ - _ - Z - _ = _
    unfold path Jet.Queries.path fee T₀ src
    ring
  have ht : Tendsto (path []) atTop (𝓝 (z + fee [])) := by
    refine (hz.add_const _).congr' (.of_forall fun R => ?_)
    rw [hp,sub_add_cancel]
  have he := (Jet.Queries.all_paths (src.extend []) (src.extend xs) N.price a b L T₀
    (Lab.level N k) (image_ne φ _ (D.seed_ne ι)) G.fixed G.drift D.all.rate ht).1
  have hu : Tendsto (net xs) atTop (𝓝 (limUnder atTop (path xs) - fee xs)) :=
    (he.sub_const _).congr' (.of_forall fun R => (hp xs R).symm)
  rw [hu.limUnder_eq]
  exact hu

theorem lab_directed {z : ℝ} (hz : Tendsto (net []) atTop (𝓝 z)) (xs ys zs : List Req)
    (hs : ∀ q ∈ ys, ((D.labSources ι Q B hv hw N k φ iso).extend xs).Supplies (Lab.level N k) q) :
    limUnder atTop (net (zs ++ ys)) ≤ limUnder atTop (net (zs ++ xs)) := by
  have ht := D.lab_paths ι Q B hv hw S a b N k φ iso hz
  refine le_of_tendsto_of_tendsto' (ht _) (ht _) fun R => ?_
  exact sub_le_sub (sub_le_sub (Jet.Queries.net_le_of_supplies _ _ N.price a b (S.actual R)
    _ (image_ne φ _ (D.seed_ne ι)) xs ys zs hs) le_rfl) le_rfl

end FLT215.Windows

#print axioms FLT215.Windows.raw_in_lab
#print axioms FLT215.Windows.labNet_eq
#print axioms FLT215.Windows.lab_paths
#print axioms FLT215.Windows.lab_directed
