import EmbeddedSurfaces.Topology.AnnularHNN
import EmbeddedSurfaces.Geometry.RimDiskRoofStep
import Mathlib.Analysis.Convex.Contractible

/-! The annular two-overlap cover of an actual space and its based
cut-surface presentation. The cut complement can be taken at width zero. -/
noncomputable section
open Function Set Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
namespace EmbeddedSurfaces.Geometry.AnnularCut
open RimIncidence Rim.RoofStep
variable {X : Type} [TopologicalSpace X] [T2Space X] (j : C(Rim.Annulus,X))
    (emb : IsOpenEmbedding j) (d : ℝ) (hd : 0 ≤ d)

def removed : Set X := j '' (univ ×ˢ Icc (-d) d)
def core : C(Circle,X) := j.comp ((ContinuousMap.id _).prodMk (.const _ (0:ℝ)))
theorem zero_band : removed j 0=range (core j) := by
  ext x
  constructor
  · rintro ⟨⟨z,t⟩,⟨_,ht⟩,rfl⟩
    have eqn : t=0 := by simpa using ht
    exact ⟨z,congrArg (fun u : ℝ => j (z,u)) eqn.symm⟩
  · rintro ⟨z,rfl⟩; exact ⟨(z,0),⟨mem_univ _,by simp⟩,rfl⟩

private def heights (b : Bool) : Set ℝ := if b then Ioi d else Iio (-d)
private def pick (b : Bool) : heights d b :=
  if h : b then ⟨d+1,by simp [heights,h]⟩ else ⟨-d-1,by simp [heights,h]⟩
private instance bankContractible (b : Bool) : ContractibleSpace (heights d b) := by
  cases b with
  | false => exact (convex_Iio (-d)).contractibleSpace ⟨_,(pick d false).property⟩
  | true => exact (convex_Ioi d).contractibleSpace ⟨_,(pick d true).property⟩
private def includeBank (b : Bool) : C(Circle × heights d b,Rim.Annulus) :=
  (ContinuousMap.id Circle).prodMap ⟨Subtype.val,continuous_subtype_val⟩
private theorem inclusionOpen (b : Bool) : IsOpenEmbedding (includeBank d b) :=
  (IsOpenEmbedding.id (X:=Circle)).prodMap ((show IsOpen (heights d b) by cases b <;> simp [heights,isOpen_Iio,isOpen_Ioi]).isOpenEmbedding_subtypeVal)
private def bank (b : Bool) := j.comp (includeBank d b)
include emb in
private theorem bankOpen (b : Bool) : IsOpenEmbedding (bank j d b) := emb.comp (inclusionOpen d b)
private def point (b : Bool) : X := bank j d b (1,pick d b)
include emb in
private theorem miss (b : Bool) : range (bank j d b) ⊆ (removed j d)ᶜ := by
  rintro _ ⟨⟨z,t⟩,rfl⟩ ⟨w,hw,eqn⟩
  have r := congrArg Prod.snd (emb.injective eqn)
  change w.2=t.val at r
  have mem : t.val ∈ Icc (-d) d := r ▸ hw.2
  have hh := t.property
  cases b with
  | false => exact (not_lt_of_ge mem.1) hh
  | true => exact (not_lt_of_ge mem.2) hh

private def radial (b : Bool) : Path ((1:Circle),(0:ℝ)) ((1:Circle),(pick d b).val) where
  toFun t := (1,t.val*(pick d b).val)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

variable (conn : IsPathConnected (removed j d)ᶜ)

/-- The center piece is the unaltered open cut complement. The satellite
is the open collar, and its two overlap components are the two banks. -/
def cover : StarCover Unit Bool X := by
  let U := (removed j d)ᶜ
  let V := range j
  let E := fun b => range (bank j d b)
  letI : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp conn
  letI : PathConnectedSpace V := emb.isEmbedding.toHomeomorph.surjective.pathConnectedSpace
    emb.isEmbedding.toHomeomorph.continuous
  letI (b : Bool) : PathConnectedSpace (E b) := (bankOpen j emb d b).isEmbedding.toHomeomorph.surjective.pathConnectedSpace
    (bankOpen j emb d b).isEmbedding.toHomeomorph.continuous
  exact {
    U := U
    V := fun _ => V
    E := fun _ => E
    center := ⟨point j d false,miss j emb d false ⟨_,rfl⟩⟩
    sideBasepoint := fun _ => ⟨j (1,0),⟨_,rfl⟩⟩
    overlapBasepoint := fun _ b => ⟨point j d b,⟨_,rfl⟩⟩
    overlap_subset_left := fun _ => miss j emb d
    overlap_subset_right := fun _ _ _ ⟨w,hw⟩ => ⟨_,hw⟩
    common := by
      rintro _ _ hu ⟨⟨z,t⟩,rfl⟩
      by_cases h : t < -d
      · exact ⟨false,⟨z,⟨t,h⟩⟩,rfl⟩
      · have ht : d<t := by
          by_contra! n
          exact hu ⟨(z,t),⟨mem_univ _,le_of_not_gt h,n⟩,rfl⟩
        exact ⟨true,⟨z,⟨t,ht⟩⟩,rfl⟩
    cover := by
      intro x
      by_cases h : x∈removed j d
      · obtain ⟨w,_,rfl⟩ := h; exact Or.inr ⟨(),w,rfl⟩
      · exact Or.inl h
    disjoint_sides := fun _ _ h => (h (Subsingleton.elim _ _)).elim
    disjoint_overlaps := by
      rintro _ u v h
      apply disjoint_left.mpr
      rintro _ ⟨⟨z,t⟩,rfl⟩ ⟨⟨y,a⟩,he⟩
      have eqn : a.val=t.val := congrArg Prod.snd (emb.injective he)
      cases u <;> cases v
      · exact h rfl
      · have ha : d<a.val := a.property
        have ht : t.val < -d := t.property
        linarith
      · have ht : d<t.val := t.property
        have ha : a.val < -d := a.property
        linarith
      · exact h rfl
    openU := ((isCompact_univ.prod isCompact_Icc).image j.continuous).isClosed.isOpen_compl
    openV := fun _ => emb.isOpen_range
    openE := fun _ b => (bankOpen j emb d b).isOpen_range
    connU := inferInstance
    connV := fun _ => inferInstance
    connE := fun _ _ => inferInstance
    preferred := false
    leftPath := fun _ _ => Transport.normalizedPathClass _ _
    rightPath := fun _ b => .mk ((radial d b).map emb.isEmbedding.toHomeomorph.continuous) }

private theorem fst_bijective {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y] (z : Circle) (t : Y) :
    Bijective (onLoops (ContinuousMap.fst : C(Circle × Y,Circle)) (z,t)) := by
  let e := product z t
  exact ⟨fun _ _ he => e.injective (Prod.ext he (Subsingleton.elim _ _)),
    fun w => ⟨e.symm (w,1), congrArg Prod.fst (e.apply_symm_apply _)⟩⟩

private theorem first_comp {U V W : Type*} {f : U → V} {g : V → W} (h : Bijective (g ∘ f)) (k : Bijective g) :
    Bijective f := ⟨fun _ _ hh => h.1 (congrArg g hh),fun y => by
      obtain ⟨u,hu⟩:=h.2 (g y); exact ⟨u,k.1 hu⟩⟩

local notation "P" => cover j emb d hd conn
def angular : (P).SideGroup () ≃* Zc :=
  let i := emb.isEmbedding.toHomeomorph
  ((loopEquiv i.toHomotopyEquiv ((1:Circle),(0:ℝ))).symm.trans
    (MulEquiv.ofBijective _ (fst_bijective 1 (0:ℝ)))).trans (winding 1)

theorem bank_isomorphisms (b : Bool) : Bijective ((P).right () b) := by
  let a := (bankOpen j emb d b).isEmbedding.toHomeomorph
  let v := emb.isEmbedding.toHomeomorph
  let z := ((1:Circle),pick d b)
  let f := includeBank d b
  let left : C(range (bank j d b),range j) := ContinuousMap.inclusion (by rintro _ ⟨w,rfl⟩; exact ⟨_,rfl⟩)
  have bf : Bijective (onLoops f z) := by
    let g := (onLoops (ContinuousMap.fst : C(Rim.Annulus,Circle)) (f z))
    apply first_comp (g:=g) _ (fst_bijective _ _)
    change Bijective (fun x => onLoops ContinuousMap.fst (f z) (onLoops f z x))
    simp_rw [←onLoops_comp]
    exact fst_bijective _ _
  let af : C(Circle × heights d b,range (bank j d b)) := a
  let vf : C(Rim.Annulus,range j) := v
  have comp : Bijective (fun x => onLoops left (a z) (onLoops af z x)) := by
    have eqn (x : Loops _ z) : onLoops left _ (onLoops af z x) =
        onLoops vf (f z) (onLoops f z x) := by
      rw [←onLoops_comp af left,←onLoops_comp f vf]
      rfl
    exact (congrArg Bijective (funext eqn)).mpr ((loopEquiv v.toHomotopyEquiv (f z)).bijective.comp bf)
  have bl : Bijective (onLoops left (a z)) :=
    ⟨fun x y h => by
      obtain ⟨u,rfl⟩ := (loopEquiv a.toHomotopyEquiv z).surjective x
      obtain ⟨u',rfl⟩ := (loopEquiv a.toHomotopyEquiv z).surjective y
      exact congrArg _ (comp.1 h),comp.2.of_comp⟩
  let p := (P).rightPath () b
  have h : (P).right () b=(rebase (_root_.Quotient.out p)).toMonoidHom.comp (onLoops left (a z)) := by
    ext x
    change toLoop (p ▷ _ ▷ p.symm)=toLoop (Path.Homotopic.Quotient.mk (_root_.Quotient.out p) ▷ _ ▷ _)
    rw [show Path.Homotopic.Quotient.mk (_root_.Quotient.out p)=p from _root_.Quotient.out_eq p]
    rfl
  rw [h]; exact (rebase (_root_.Quotient.out p)).bijective.comp bl


include emb in
/-- The side inclusion is injective by restricting to the core circle. -/
private theorem side_injective (essential : Injective (onLoops (core j) 1)) : Injective ((P).fromV ()) := by
  let i := emb.isEmbedding.toHomeomorph
  let horizontal : C(Circle,Rim.Annulus) := (ContinuousMap.id _).prodMk (.const _ 0)
  let b : C(Circle,range j) := (i : C(Rim.Annulus,range j)).comp horizontal
  have sur : Surjective (onLoops horizontal 1) := by
    intro x
    refine ⟨(product (1:Circle) (0:ℝ) x).1,(product (1:Circle) (0:ℝ)).injective (Prod.ext ?_ (Subsingleton.elim _ _))⟩
    change onLoops ContinuousMap.fst _ (onLoops horizontal 1 _)=_
    rw [←onLoops_comp]
    apply toPathClass_injective
    change (toPathClass _).map (ContinuousMap.id Circle)=_
    generalize toPathClass ((product (1:Circle) (0:ℝ) x).1)=v
    induction v using Path.Homotopic.Quotient.ind with | mk z => rfl
  have sur' : Surjective (onLoops b 1) := by
    intro x
    obtain ⟨w,rfl⟩ := (loopEquiv i.toHomotopyEquiv (horizontal 1)).surjective x
    obtain ⟨a,rfl⟩ := sur w
    exact ⟨a,onLoops_comp horizontal (i : C(Rim.Annulus,range j)) 1 a⟩
  let u : C(range j,X) := into (range j)
  let access := (P).connectingPath () false
  let a := _root_.Quotient.out access
  have eqn (x : Loops Circle 1) : (P).fromV () (onLoops b 1 x) = rebase a (onLoops (core j) 1 x) := by
    change mapBasedLoops u access (onLoops b 1 x)=_
    rw [show access=Path.Homotopic.Quotient.mk a from (_root_.Quotient.out_eq access).symm]
    rw [←rebase_mapBased,←onLoops_comp]
    rfl
  intro x y hxy
  obtain ⟨x,rfl⟩ := sur' x
  obtain ⟨y,rfl⟩ := sur' y
  rw [eqn,eqn] at hxy
  exact congrArg _ (essential ((rebase a).injective hxy))

variable (essential : Injective (onLoops (core j) 1))
/-- The cut group is the fundamental group of the actual open complement
of the closed collar. Its two peripheral classes come from the two banks. -/
def cut := AnnularHNN.cut (P) (bank_isomorphisms j emb d hd conn)
  (angular j emb d hd conn) (side_injective j emb d hd conn essential)

/-- The HNN equivalence for a nonseparating annular cut with essential
core. It identifies the genuine cut inclusion and the based annular
traversal via the two formulas below. -/
def presentation : Loops X (P).basepoint ≃* (cut j emb d hd conn essential).extension :=
  AnnularHNN.presentation (P) rfl _ _ _

theorem cut_inclusion (x : (P).CenterGroup) :
    presentation j emb d hd conn essential ((P).fromU x)=HNNExtension.of x :=
  AnnularHNN.presentation_vertex .. 

theorem stable_letter :
    presentation j emb d hd conn essential ((P).stableLetter () true)=HNNExtension.t :=
  AnnularHNN.presentation_letter .. 

/-- A based homology detector of value +1 certifies injectivity on the
core circle. The access may be any specified path to its initial point. -/
theorem essential_of_character {q : X} (p : Path q (core j 1)) (χ : Loops X q →* Zc)
    (val : χ (rebase p (meridian (core j) 1))=.ofAdd 1) :
    Injective (onLoops (core j) 1) := by
  let e := winding (1:Circle)
  let W := χ.comp ((rebase p).toMonoidHom.comp ((onLoops (core j) 1).comp e.symm.toMonoidHom))
  have eqn (a : Zc) : W a=a := by
    rw [MonoidHom.apply_mint _ W,show W (.ofAdd 1)=.ofAdd 1 from val]
    exact (MonoidHom.apply_mint Zc (MonoidHom.id Zc) a).symm
  intro x y hxy
  apply e.injective
  rw [←eqn (e x),←eqn (e y)]
  change χ (rebase p (onLoops (core j) 1 (e.symm (e x))))=χ (rebase p (onLoops (core j) 1 (e.symm (e y))))
  rw [MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply,hxy]

end EmbeddedSurfaces.Geometry.AnnularCut
#print axioms EmbeddedSurfaces.Geometry.AnnularCut.cover
#print axioms EmbeddedSurfaces.Geometry.AnnularCut.bank_isomorphisms
#print axioms EmbeddedSurfaces.Geometry.AnnularCut.presentation
#print axioms EmbeddedSurfaces.Geometry.AnnularCut.stable_letter
