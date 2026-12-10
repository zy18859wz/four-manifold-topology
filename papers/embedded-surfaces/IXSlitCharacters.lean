import IXSurfaceSlitConnectivity
import OAI.AlgebraicTopology.VanKampen.UniversalProperty
import Mathlib.Analysis.Convex.Contractible

/-! Characters of a surface containing a proper ribbon running between different
boundary circles. An arbitrary character on the open arc complement and a single
free value give a unique character of the original surface. -/
noncomputable section
open Function Set Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.SurfaceSlit.Characters
variable {X : Type} [TopologicalSpace X] {P : Set X} (J : Ribbon P)

/-- Delete only the actual central arc, including both boundary endpoints. -/
def openPart : Set X := (range (fun t : I => J.chart (t,0)))ᶜ

private def half : Bool → Set ℝ
  | false => Iio 0
  | true => Ioi 0
private def height : (b : Bool) → half b
  | false => ⟨-1,by change (-1:ℝ)<0; norm_num⟩
  | true => ⟨1,by change (0:ℝ)<1; norm_num⟩
private instance (b : Bool) : ContractibleSpace (half b) := by
  cases b
  · exact (convex_Iio (0:ℝ)).contractibleSpace ⟨_,(height false).property⟩
  · exact (convex_Ioi (0:ℝ)).contractibleSpace ⟨_,(height true).property⟩
local instance : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩

private def bank (b : Bool) : C(I × half b,X) :=
  J.chart.comp ((ContinuousMap.id I).prodMap ⟨Subtype.val,continuous_subtype_val⟩)
private theorem bank_open (b : Bool) : IsOpenEmbedding (bank J b) :=
  J.embed.comp ((IsOpenEmbedding.id (X:=I)).prodMap ((show IsOpen (half b) by cases b; exact isOpen_Iio; exact isOpen_Ioi).isOpenEmbedding_subtypeVal))
private theorem bank_off (b : Bool) : range (bank J b) ⊆ openPart J := by
  rintro _ ⟨⟨t,v⟩,rfl⟩ ⟨s,eqn⟩
  have e : 0=v.val := congrArg Prod.snd (J.embed.injective eqn)
  cases b
  · exact (show v.val<0 from v.property).ne e.symm
  · exact (show 0<v.val from v.property).ne e

/-- The physical point on the negative bank opposite the initial endpoint of the arc. -/
def base : openPart J := ⟨_,bank_off J false (mem_range_self (f:=bank J false) (0,height false))⟩

variable [CompactSpace X] [T2Space X] [PathConnectedSpace X] (E : P≃ₜBool×Circle)
    (distinct : (E (Relative.trace J false 0)).1 ≠ (E (Relative.trace J true 0)).1)

/-- The complement of the central arc and the open product ribbon form a
two-open cover. Their intersection consists of the two contractible banks. -/
def cover : StarCover Unit Bool X := by
  letI : PathConnectedSpace (openPart J) := isPathConnected_iff_pathConnectedSpace.mp (Connectivity.arc_nonseparating J E distinct)
  letI : ContractibleSpace (range J.chart) := J.embed.isEmbedding.toHomeomorph.symm.contractibleSpace
  letI (b : Bool) : ContractibleSpace (range (bank J b)) := (bank_open J b).isEmbedding.toHomeomorph.symm.contractibleSpace
  exact {
    U := openPart J
    V := fun _=>range J.chart
    E := fun _ b=>range (bank J b)
    center := base J
    sideBasepoint := fun _=>⟨_,mem_range_self (f:=J.chart) (0,0)⟩
    overlapBasepoint := fun _ b=>⟨_,mem_range_self (f:=bank J b) (0,height b)⟩
    overlap_subset_left := fun _=>bank_off J
    overlap_subset_right := fun _ _ _ ⟨q,hq⟩=>⟨(q.1,q.2.val),hq⟩
    common := by
      rintro _ _ ho ⟨⟨t,v⟩,rfl⟩
      have hn : v≠0 := by rintro rfl; exact ho ⟨t,rfl⟩
      rcases lt_or_gt_of_ne hn with h|h
      · exact ⟨false,⟨t,⟨v,h⟩⟩,rfl⟩
      · exact ⟨true,⟨t,⟨v,h⟩⟩,rfl⟩
    cover := by
      intro x
      by_cases h : x∈range (fun t : I=>J.chart (t,0))
      · obtain ⟨t,rfl⟩:=h; exact Or.inr ⟨(),_,rfl⟩
      · exact Or.inl h
    disjoint_sides := fun _ _ h=>(h (Subsingleton.elim _ _)).elim
    disjoint_overlaps := by
      rintro _ b c ne
      apply disjoint_left.mpr
      rintro _ ⟨⟨_,s⟩,rfl⟩ ⟨⟨_,t⟩,eqn⟩
      have eqv : t.val=s.val := congrArg Prod.snd (J.embed.injective eqn)
      cases b <;> cases c
      · exact ne rfl
      · exact (show s.val<0 from s.property).not_gt (eqv ▸ (show 0<t.val from t.property))
      · exact (show 0<s.val from s.property).not_gt (eqv ▸ (show t.val<0 from t.property))
      · exact ne rfl
    openU := (isCompact_range (J.chart.continuous.comp (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
    openV := fun _=>J.embed.isOpen_range
    openE := fun _ b=>(bank_open J b).isOpen_range
    connU := inferInstance
    connV := fun _=>inferInstance
    connE := fun _ _=>inferInstance
    preferred := false
    leftPath := fun _ _=>Transport.normalizedPathClass _ _
    rightPath := fun _ _=>Transport.normalizedPathClass _ _ }

abbrev diagram := cover J E distinct

/-- All values in an arbitrary target group are allowed on the nonpreferred
stable letter while fixing an arbitrary homomorphism on the arc complement. -/
def equivalence (G : Type) [Group G] :
    (Loops X (base J).val →* G) ≃ ((Loops (openPart J) (base J) →* G) × G) := by
  let D:=diagram J E distinct
  letI : ContractibleSpace (D.V ()) := J.embed.isEmbedding.toHomeomorph.symm.contractibleSpace
  letI (b : Bool) : ContractibleSpace (D.E () b) := (bank_open J b).isEmbedding.toHomeomorph.symm.contractibleSpace
  let eval (f : Loops X D.basepoint →* G) := (f.comp D.fromU,f (D.stableLetter () true))
  apply Equiv.ofBijective eval
  constructor
  · intro f g eqn
    apply D.unique_lift (congrArg Prod.fst eqn)
    · rintro ⟨⟩; ext p; rw [Subsingleton.elim p 1]; simp
    · rintro ⟨⟩ (_|_)
      · change f (D.stableLetter () D.preferred)=g (D.stableLetter () D.preferred)
        simp
      · exact congrArg Prod.snd eqn
  · rintro ⟨f,a⟩
    let letter (_ : Unit) (b : Bool) := if b then a else 1
    have matchPieces : D.Compatible f (fun _=>1) letter := by
      refine ⟨fun _=>rfl,?_⟩
      rintro ⟨⟩ b p
      rw [Subsingleton.elim p 1]
      simp
    obtain ⟨F,hF,_⟩:=D.mapping matchPieces
    exact ⟨F,Prod.ext hF.1 (hF.2.2 () true)⟩

end EmbeddedSurfaces.Geometry.SurfaceSlit.Characters
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Characters.cover
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Characters.equivalence
