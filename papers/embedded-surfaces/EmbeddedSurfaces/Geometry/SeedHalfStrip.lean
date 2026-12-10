import EmbeddedSurfaces.Geometry.SeedCollaredNonseparation
import EmbeddedSurfaces.Geometry.SeedFirstChords

/-! Confine smoothing to one side of the original core. Its basepoint
lies on the outer edge of the new cylinder and the entire new chart misses
it. The path around the old strip also connects the ends of this strip. -/
noncomputable section
open Set Function Topology ContinuousMap
namespace EmbeddedSurfaces.Geometry.HalfStrip
open MarkedAnnulusPaths Seed.FirstChords
abbrev inner : Set Cylinder := {z | 0<z.2 ∧ z.2<1}
def up (t : unitInterval) : unitInterval := ⟨(1+t.val)/2,by constructor <;> linarith [t.2.1,t.2.2]⟩
def shift : C(Cylinder,Cylinder) := ⟨fun z => (z.1,up z.2),continuous_fst.prodMk (by apply Continuous.subtype_mk; fun_prop)⟩
def outer : Set Cylinder := {z | (1/2:ℝ)<(z.2:ℝ) ∧ z.2<1}
private theorem shift_image : shift '' inner = outer := by
  ext z
  constructor
  · rintro ⟨q,⟨lo,hi⟩,rfl⟩
    exact ⟨show (1/2:ℝ)<(1+q.2.val)/2 by linarith [show 0<q.2.val from lo],
      show (1+q.2.val)/2<1 by linarith [show q.2.val<1 from hi]⟩
  · rintro ⟨lo,hi⟩
    change z.2.val<1 at hi
    let t : unitInterval:=⟨2*z.2.val-1,by constructor <;> linarith⟩
    exact ⟨(z.1,t),⟨show 0<2*z.2.val-1 by linarith,show 2*z.2.val-1<1 by linarith⟩,
      Prod.ext rfl (Subtype.ext (show (1+(2*z.2.val-1))/2=z.2.val by ring))⟩
theorem shift_embedding : IsEmbedding shift :=
  (shift.continuous.isClosedEmbedding (by
    intro x y h
    have e:=congrArg (fun q : Cylinder => q.2.val) h
    change (1+x.2.val)/2=(1+y.2.val)/2 at e
    have f:=congrArg (fun q : Cylinder => q.1) h
    exact Prod.ext f (Subtype.ext (by linarith)))).isEmbedding

variable {X : Type} [TopologicalSpace X] (S : C(Cylinder,X))
theorem image : (S.comp shift) '' inner=S '' outer := by rw [←shift_image,image_image]; rfl

theorem open_inner (E : IsEmbedding S) (O : IsOpen (S '' inner)) : IsOpen ((S.comp shift) '' inner) := by
  rw [image]
  have h : IsOpen outer := isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)
  obtain ⟨V,hV,eqn⟩:=E.toIsInducing.isOpen_iff.mp h
  have he : S '' outer=V∩S '' inner := by
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨(show q∈S ⁻¹' V from eqn ▸ hq),q,⟨show 0<q.2.val by linarith [hq.1],hq.2⟩,rfl⟩
    · rintro ⟨hv,⟨q,_,rfl⟩⟩
      exact ⟨q,eqn ▸ hv,rfl⟩
  rw [he]; exact hV.inter O

theorem zero (z : Circle) : (S.comp shift) (z,0)=S (z,half) :=
  congrArg S (Prod.ext rfl (Subtype.ext (by change (1+(0:ℝ))/2=1/2; norm_num)))
theorem one (z : Circle) : (S.comp shift) (z,1)=S (z,1) :=
  congrArg S (Prod.ext rfl (Subtype.ext (by change (1+(1:ℝ))/2=1; norm_num)))

theorem outside (E : IsEmbedding S) (out : JoinedIn (S '' inner)ᶜ (S upper) (S lower)) :
    JoinedIn ((S.comp shift) '' inner)ᶜ ((S.comp shift) upper) ((S.comp shift) lower) := by
  rw [image,one,zero]
  have sub : outer⊆inner := fun z h => ⟨show 0<z.2.val by linarith [h.1],h.2⟩
  refine (out.mono (compl_subset_compl.mpr (image_mono sub))).trans ?_
  let p : Path (0:unitInterval) half := ⟨⟨fun u => u*half,continuous_id.mul continuous_const⟩,zero_mul _,one_mul _⟩
  let lift : C(unitInterval,X) := S.comp ((ContinuousMap.const _ (1:Circle)).prodMk (.id _))
  refine ⟨p.map lift.continuous,?_⟩
  rintro t ⟨q,hq,e⟩
  have he : q=((1:Circle),p t) := E.injective e
  have above:=hq.1; rw [he] at above
  change (1/2:ℝ)<t.val*(1/2) at above
  linarith [t.property.2]
end EmbeddedSurfaces.Geometry.HalfStrip
#print axioms EmbeddedSurfaces.Geometry.HalfStrip.open_inner
#print axioms EmbeddedSurfaces.Geometry.HalfStrip.outside
