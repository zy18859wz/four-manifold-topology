import EmbeddedSurfaces.Algebra.ConjugatedDouble
import EmbeddedSurfaces.Algebra.OddDoublePresentation

/-! The two-stage subgroup-normal-form criterion for the odd page HNN.
The intermediate old vertex can have any actual group type: an explicitly
based equivalence to the first pushout transports its generators. -/
noncomputable section
set_option quotPrecheck false
open Function
namespace EmbeddedSurfaces.ConjugatedOdd
open Amalgam Alexander DoubleEmbedding
local notation "Z" => Multiplicative ℤ
variable {U : Type v} [Group U] {G K G' K' : Type u} [Group G] [Group K] [Group G'] [Group K']
variable (L : Z × Z →* G) (k : Marking K) (f : U →* G) (C W : Subgroup U)
variable (γ : Z ≃* C) (η : Z ≃* W) (l : K)
local notation "R" => RimSurgery.knotEdge k.meridian
local notation "P" => GroupPushout L R
variable (V : G' ≃* GroupPushout L (RimSurgery.knotEdge k.meridian)) (L' : Z × Z →* G') (k' : Marking K') (l' : K')
local notation "R'" => RimSurgery.knotEdge k'.meridian
local notation "P'" => GroupPushout L' R'
local notation "UL" => (left L R).comp f
local notation "L₁" => right L R (l,1)
local notation "L₂" => right L' R' (l',1)
local notation "old" => (left L' R').comp V.symm.toMonoidHom
private theorem incl_faithful : Injective (incl C) := by
  apply Monoid.PushoutI.of_injective (i:=false)
  rintro (_|_); exact Subtype.val_injective; exact fun _ _ h => congrArg Prod.fst h

private theorem extension_null {A : Type*} [Group A] (z : Extension C →* A)
    (base : ∀ x, z (incl C x)=1) (hs : z (stable C)=1) (x) : z x=1 := by
  have all : z=1 := by
    apply Monoid.PushoutI.hom_ext_nonempty
    rintro (_|_)
    · exact MonoidHom.ext base
    · apply MonoidHom.ext
      rintro ⟨c,n⟩
      let j := right C.subtype (MonoidHom.inl C Z)
      have a : j (c,1)=incl C c := (edge_identification _ _ c).symm
      have b : j (1,n)=(stable C)^n.toAdd := by
        change j ((MonoidHom.inr C Z) n) = _
        exact MonoidHom.apply_mint _ (j.comp (MonoidHom.inr C Z)) n
      change z (j (c,n))=1
      have e : ((c,n) : C × Z)=(c,1)*(1,n) := by simp
      rw [e,map_mul,map_mul,a,b,base,map_zpow,hs,one_zpow,one_mul]
  rw [all]; rfl

variable (χ : G →* Z) (detect : ∀ z, χ (L z) = z.1)
def firstCharacter : P →* Z := lift L R χ (k.character.comp (MonoidHom.fst K Z)) (MonoidHom.ext fun z =>
  (detect z).trans (character_powers k z.1).symm)
local notation "χ₁" => firstCharacter L k χ detect
variable (seam : ∀ z : Z, L (1,z)= f (γ z : U)) (null : ∀ x, χ (f x)=1) (hf : Injective f)
variable (zero : k.character l=1) (infinite : orderOf l=0)
variable (detect' : ∀ z, firstCharacter L k χ detect (V (L' z))=z.1)
variable (seam' : ∀ z : Z, V (L' (1,z))=left L (RimSurgery.knotEdge k.meridian) (f (η z : U)))
variable (zero' : k'.character l'=1) (infinite' : orderOf l'=0)
include γ η χ detect seam null hf zero infinite detect' seam' zero' infinite' in
/-- It suffices to compute the two page maps and the second-forward,
first-backward stable circuit in their one common terminal marking. -/
theorem injective (ρ : OddDouble.Surface C W →* P')
    (up : ∀ x, ρ (OddDouble.upper C W x)=old (left L R (f x)))
    (down : ∀ x, ρ (OddDouble.lower C W x)=MulAut.conj (old L₁) (old (left L R (f x))))
    (across : ρ (OddDouble.stableLoop C W)=L₂*(old L₁)⁻¹) : Injective ρ := by
  obtain ⟨j,hj,base,conj₁⟩ := ConjugatedDouble.extension_embedding L k f C γ l seam χ detect null hf zero infinite
  let J := V.symm.toMonoidHom.comp j
  let W' := W.map (incl C)
  let σ : Z ≃* W' := η.trans (W.equivMapOfInjective (incl C) (incl_faithful C))
  have shape (z : Z) : (σ z : Extension C)=incl C (η z : U) := rfl
  have incidence (z : Z) : L' (1,z)=J (σ z : Extension C) := by
    apply V.injective
    change V (L' (1,z)) = V (V.symm (j (σ z : Extension C)))
    rw [MulEquiv.apply_symm_apply,shape,base,seam']
  have ker (x) : χ₁ (j x)=1 := by
    apply extension_null C ((χ₁).comp j)
    · intro y; change χ₁ (j (incl C y))=1
      rw [base]; exact (lift_left ..).trans (null y)
    · change χ₁ (j (stable C))=1
      rw [conj₁]
      exact (lift_right ..).trans zero
  have nul (x) : ((χ₁).comp V.toMonoidHom) (J x)=1 := by
    change χ₁ (V (V.symm (j x)))=1; rw [MulEquiv.apply_symm_apply]; exact ker _
  obtain ⟨h,hhi,orig,conj₂⟩ := ConjugatedDouble.extension_embedding L' k' J W' σ l'
    incidence ((χ₁).comp V.toMonoidHom) detect' nul (V.symm.injective.comp hj) zero' infinite'
  let combined := h.comp (OddDouble.embed C W)
  have eq : ρ=combined := by
    apply OddDouble.pages_ext
    · intro x
      change ρ _=h (OddDouble.embed C W (OddDouble.upper C W x))
      rw [up,show (OddDouble.embed C W) (OddDouble.upper C W x) = _ from OddDouble.embed_firstVertex C W x]
      change _=h (incl W' (incl C x))
      rw [orig]
      exact congrArg old (base x).symm
    · intro x
      change ρ _=h (OddDouble.embed C W (OddDouble.lower C W x))
      rw [down,show (OddDouble.embed C W) (OddDouble.lower C W x) = _ from OddDouble.embed_secondVertex C W x]
      change _=h (incl W' (stable C) * incl W' (incl C x) * (incl W' (stable C))⁻¹)
      rw [map_mul,map_mul,map_inv,orig,orig]
      change _=old (j (stable C)) * old (j (incl C x)) * (old (j (stable C)))⁻¹
      rw [conj₁,base,MulAut.conj_apply]
    · change ρ _=h (OddDouble.embed C W (OddDouble.stableLoop C W))
      rw [across,OddDouble.embed_stable,map_mul,map_inv,conj₂,orig]
      exact congrArg (fun t => L₂*(old t)⁻¹) conj₁.symm
  rw [eq]
  exact hhi.comp (OddDouble.embed_injective C W)
end EmbeddedSurfaces.ConjugatedOdd
#print axioms EmbeddedSurfaces.ConjugatedOdd.injective
