import SurgerySequence
import SeedDiskCentralizer
import EmbeddedSurfaces.Algebra.OddDouble

/-! The one- and two-longitude centralizer extensions of §5 embed in the
actual ambient disk/rim pushouts. This realizes the subgroup calculations
for the even and odd formal surface presentations inside those groups. -/
namespace EmbeddedSurfaces.VerticalSeed
open Alexander Amalgam DoubleEmbedding SurgerySpan RecognizedTower
universe u v
local notation "Z" => Multiplicative ℤ
local notation "z₁" => Multiplicative.ofAdd (1:ℤ)
variable {U : Type v} [Group U]

/-- An embedded subgroup of the marked old group, with null homology and
meridional commutation for every element. -/
structure Horizontal (U : Type v) [Group U] (a : MarkedGroup.{u}) where
  ι : U →* a.carrier
  faithful : Function.Injective ι
  derived : ∀ x, ι x ∈ commutator a.carrier
  central : ∀ x, Commute a.mark.meridian (ι x)

variable {a k : MarkedGroup.{u}} (f : Horizontal U a) (C : Subgroup U) (γ : Z ≃* C) (kn : KnotDatum k)
abbrev w := (γ z₁ : U)
abbrev h := f.ι (w C γ)
abbrev l := Rim.oldEdge a.mark (h f C γ) (f.central _)
abbrev j := RimSurgery.knotEdge k.mark.meridian
abbrev L := left (l f C γ) (j (k := k))
abbrev J := right (l f C γ) (j (k := k))
abbrev small := edge C.subtype (MonoidHom.inl C Z)
abbrev large := edge (l f C γ) (j (k := k))
private def δ : C →* Z × Z := (MonoidHom.inr Z Z).comp γ.symm.toMonoidHom
private def newVertex : C × Z →* k.carrier × Z :=
  ((zpowersHom k.carrier kn.longitude).comp (MonoidHom.snd C Z)).prod
    (γ.symm.toMonoidHom.comp (MonoidHom.fst C Z))
private def vertex : (b : Bool) → Vertex U (C × Z) b →* Vertex a.carrier (k.carrier × Z) b
  | false => f.ι
  | true => newVertex C γ kn

theorem marked_power (c : C) : w C γ ^ (γ.symm c).toAdd = (c : U) := by
  exact congrArg Subtype.val (((MonoidHom.apply_mint _ γ.toMonoidHom (γ.symm c)).symm).trans (γ.apply_symm_apply c))

private theorem incidence (b : Bool) :
    (vertex f C γ kn b).comp (small C b) = (large (k := k) f C γ b).comp (δ C γ) := by
  cases b
  · apply MonoidHom.ext
    intro c
    change f.ι (c:U) = a.mark.meridian ^ (0:ℤ) * f.ι (w C γ) ^ (γ.symm c).toAdd
    rw [zpow_zero,one_mul,← map_zpow,marked_power]
  · apply MonoidHom.ext
    intro c
    apply Prod.ext
    · change kn.longitude ^ (0:ℤ) = k.mark.meridian ^ (0:ℤ)
      rw [zpow_zero,zpow_zero]
    · rfl

noncomputable def extension : DoubleEmbedding.Extension C →* Rim.Pushout a.mark k.mark (h f C γ) (f.central _) :=
  Amalgam.induced (small C) (large f C γ) (δ C γ) (vertex f C γ kn) (incidence f C γ kn)

theorem extension_base (x : U) :
    extension f C γ kn (incl C x) = L (k := k) f C γ (f.ι x) := Amalgam.induced_of (small C) (large f C γ) (δ C γ) (vertex f C γ kn) (incidence f C γ kn) false x

theorem extension_leaf (b : C × Z) : extension f C γ kn (right C.subtype (MonoidHom.inl C Z) b) =
    J f C γ (kn.longitude ^ b.2.toAdd,γ.symm b.1) := Amalgam.induced_of (small C) (large f C γ) (δ C γ) (vertex f C γ kn) (incidence f C γ kn) true b

theorem extension_stable : extension f C γ kn (stable C) = J f C γ (kn.longitude,1) := by
  rw [stable,extension_leaf]; simp

private theorem heq (n : Z) : h f C γ ^ n.toAdd = f.ι (γ n : C) := by
  rw [← map_zpow]
  exact congrArg f.ι (congrArg Subtype.val (MonoidHom.apply_mint _ γ.toMonoidHom n).symm)

theorem edge_injective : Function.Injective (l f C γ) := by
  rintro ⟨n,b⟩ ⟨m,c⟩ he
  have hz : a.mark.character (h f C γ) = 1 := Group.Abelianization.commutator_le_ker _ (f.derived _)
  have hm : n = m := (Rim.character_oldEdge a.mark _ _ hz (n,b)).symm.trans
    ((congrArg a.mark.character he).trans (Rim.character_oldEdge a.mark _ _ hz (m,c)))
  subst m
  change a.mark.meridian ^ n.toAdd * h f C γ ^ b.toAdd = a.mark.meridian ^ n.toAdd * h f C γ ^ c.toAdd at he
  have hbc := mul_left_cancel he
  rw [heq,heq] at hbc
  exact Prod.ext rfl (γ.injective (Subtype.ext (f.faithful hbc)))

theorem old_reflects (x : U) (hx : f.ι x ∈ (l f C γ).range) : x ∈ C := by
  obtain ⟨⟨n,b⟩,h⟩ := hx
  have hz (z : U) : a.mark.character (f.ι z) = 1 := Group.Abelianization.commutator_le_ker _ (f.derived _)
  have hn : n = 1 := (Rim.character_oldEdge a.mark _ _ (hz _) (n,b)).symm.trans
    ((congrArg a.mark.character h).trans (hz _))
  subst n
  change a.mark.meridian ^ (0:ℤ) * VerticalSeed.h f C γ ^ b.toAdd = f.ι x at h
  rw [zpow_zero,one_mul,heq] at h
  exact f.faithful h ▸ (γ b).property

theorem extension_injective : Function.Injective (extension f C γ kn) := by
  apply Amalgam.induced_injective
  · intro i
    cases i
    · exact f.faithful
    · apply (injective_iff_map_eq_one _).mpr
      rintro ⟨c,n⟩ h
      have hc : γ.symm c = 1 := congrArg Prod.snd h
      have hn : kn.longitude ^ n.toAdd = 1 := congrArg Prod.fst h
      have hn' : n = 1 := by
        by_contra hne
        exact kn.independent _ hne (hn ▸ (Subgroup.zpowers _).one_mem)
      exact Prod.ext (γ.symm.injective (hc.trans (map_one _).symm)) hn'
  · intro i; cases i
    · exact Subtype.val_injective
    · exact (fun _ _ he => congrArg Prod.fst he)
  · intro i; cases i
    · exact edge_injective f C γ
    · exact (Rim.proj_split k.mark).injective
  · exact fun _ _ he => γ.symm.injective (congrArg Prod.snd he)
  · intro i x hx
    cases i
    · exact ⟨⟨x,old_reflects f C γ x hx⟩,rfl⟩
    · obtain ⟨c,n⟩ := x
      obtain ⟨⟨m,b⟩,h⟩ := hx
      have hm : k.mark.meridian ^ m.toAdd = kn.longitude ^ n.toAdd := congrArg Prod.fst h
      have he : n = 1 := by by_contra h'; exact kn.independent _ h' ⟨_,hm⟩
      exact ⟨c,Prod.ext rfl he.symm⟩

/-- The old horizontal subgroup extended by the genuine surgery longitude
is normalized again in the new marked group. -/
noncomputable def extend : Horizontal (DoubleEmbedding.Extension C) (PreliminarySpectrum.rim a k (h f C γ) (f.central _)) where
  ι := extension f C γ kn
  faithful := extension_injective f C γ kn
  derived := by
    intro x
    let M := commutator (Rim.Pushout a.mark k.mark (h f C γ) (f.central _))
    let S := M.comap (extension f C γ kn)
    suffices hS : S = ⊤ by exact (hS ▸ Subgroup.mem_top x : x ∈ S)
    apply generated_by_vertices
    · rintro _ ⟨z,rfl⟩
      change extension f C γ kn (incl C z) ∈ M
      rw [extension_base]
      have hz := Subgroup.mem_map_of_mem (L (k := k) f C γ) (f.derived z)
      rw [map_commutator_eq] at hz
      exact Subgroup.commutator_mono le_top le_top hz
    · rintro _ ⟨⟨c,n⟩,rfl⟩
      change extension f C γ kn (right _ _ _) ∈ M
      rw [extension_leaf]
      let b := (J (k := k) f C γ).comp (MonoidHom.inl k.carrier Z)
      have hℓ := Subgroup.mem_map_of_mem b kn.nullHomology
      rw [map_commutator_eq] at hℓ
      have hc : extension f C γ kn (incl C (c:U)) ∈ M := by
        rw [extension_base]
        have hz := Subgroup.mem_map_of_mem (L (k := k) f C γ) (f.derived (c:U))
        rw [map_commutator_eq] at hz
        exact Subgroup.commutator_mono le_top le_top hz
      have he := congrArg (extension f C γ kn) (edge_identification C.subtype (MonoidHom.inl C Z) c)
      rw [extension_leaf] at he
      have hprod : (kn.longitude ^ n.toAdd, γ.symm c) = (kn.longitude,1) ^ n.toAdd * (1,γ.symm c) := by simp
      rw [hprod,map_mul,map_zpow]
      apply M.mul_mem (M.zpow_mem (Subgroup.commutator_mono le_top le_top hℓ) _)
      apply Eq.mp _ hc
      apply congrArg (· ∈ M)
      exact he.trans (by simp)
  central := by
    intro x
    let μ := ProductRecognition.coreMeridian a.mark k.mark (h f C γ) (f.central _)
    let S := (Subgroup.centralizer {μ}).comap (extension f C γ kn)
    have hS : S = ⊤ := by
      apply generated_by_vertices
      · rintro _ ⟨z,rfl⟩
        apply Subgroup.mem_centralizer_singleton_iff.mpr
        change Commute (extension f C γ kn (incl C z)) μ
        have hm : μ = L (k := k) f C γ a.mark.meridian :=
          ConcreteRimStep.meridian_identification a.mark k.mark f.ι (w C γ) (f.central _)
        rw [hm,extension_base]
        exact (f.central z).symm.map _
      · rintro _ ⟨⟨b,n⟩,rfl⟩
        apply Subgroup.mem_centralizer_singleton_iff.mpr
        change Commute (extension f C γ kn (right _ _ _)) μ
        rw [extension_leaf]
        exact ((kn.commutes.zpow_right n.toAdd).symm.prod (Commute.one_right _)).map _
    exact (Subgroup.mem_centralizer_singleton_iff.mp (show x ∈ S by rw [hS]; exact Subgroup.mem_top _)).symm

/-- Normalization passes to any embedded subgroup of the displayed model. -/
def Horizontal.restrict {V : Type*} [Group V] {a : MarkedGroup.{u}} {U : Type*} [Group U]
    (f : Horizontal U a) (e : V →* U) (he : Function.Injective e) : Horizontal V a :=
  ⟨f.ι.comp e,f.faithful.comp he,fun x => f.derived (e x),fun x => f.central (e x)⟩

/-- The actual normalized, injective even-double map into the exterior
pushout, via the rigorously embedded one-longitude model. -/
noncomputable def even : Horizontal (DoubleEmbedding.Double C) (PreliminarySpectrum.rim a k (h f C γ) (f.central _)) :=
  (extend f C γ kn).restrict (DoubleEmbedding.embed C) (DoubleEmbedding.embed_injective C)

theorem even_first_word (x y : U) :
    (even f C γ kn).ι (left C.subtype C.subtype x * right C.subtype C.subtype y) =
      L (k := k) f C γ (f.ι x) * J f C γ (kn.longitude,1) * L (k := k) f C γ (f.ι y) * (J f C γ (kn.longitude,1))⁻¹ := by
  change extension f C γ kn (DoubleEmbedding.embed C (left C.subtype C.subtype x * right C.subtype C.subtype y)) = _
  rw [map_mul,DoubleEmbedding.embed_left,DoubleEmbedding.embed_right,map_mul,
    MulAut.conj_apply,map_mul,map_mul,map_inv,extension_stable,extension_base,extension_base]
  group

private theorem incl_injective : Function.Injective (incl C) := by
  apply Monoid.PushoutI.of_injective (i := false)
  intro i
  cases i
  · exact Subtype.val_injective
  · exact fun _ _ h => congrArg Prod.fst h

variable (W : Subgroup U) (η : Z ≃* W)
noncomputable def secondCoordinate : Z ≃* W.map (incl C) :=
  η.trans (W.equivMapOfInjective (incl C) (incl_injective C))

variable {k₂ : MarkedGroup.{u}} (kn₂ : KnotDatum k₂)
noncomputable abbrev afterFirst := extend f C γ kn
noncomputable abbrev afterSecond :=
  extend (afterFirst f C γ kn) (W.map (incl C)) (secondCoordinate C W η) kn₂

/-- The actual normalized, injective odd-surface HNN map after both
vertical surgeries, in the iterated rim pushout itself. -/
noncomputable def odd :=
  (afterSecond f C γ kn W η kn₂).restrict (OddDouble.embed C W) (OddDouble.embed_injective C W)

theorem odd_first_word :
    (odd f C γ kn W η kn₂).ι HNNExtension.t =
      J (afterFirst f C γ kn) (W.map (incl C)) (secondCoordinate C W η) (kn₂.longitude,1) *
      (L (k := k₂) (afterFirst f C γ kn) (W.map (incl C)) (secondCoordinate C W η)
        (J f C γ (kn.longitude,1)))⁻¹ := by
  change extension (afterFirst f C γ kn) _ _ kn₂ ((OddDouble.embed C W) HNNExtension.t) = _
  rw [OddDouble.embed_stable,map_mul,map_inv,extension_stable,extension_base]
  exact congrArg₂ (· * ·) rfl (congrArg Inv.inv (congrArg (L (k := k₂) (afterFirst f C γ kn) _ (secondCoordinate C W η)) (extension_stable f C γ kn)))

/-- The first horizontal free group inside the actual preliminary disk
amalgam. The only knot-specific input beyond its rank-two peripheral
centralizer is null homology of each preferred longitude. -/
def diskHorizontal {I : Type v} {D : I → Type u} [∀ i, Group (D i)] (marks : ∀ i, Marking (D i))
    (per : ∀ i, SeedDiskCentralizer.Peripheral (marks i))
    (zero : ∀ i, (per i).longitude ∈ commutator (D i)) :
    Horizontal (FreeGroup I) (⟨SeedDiskCentralizer.Ambient marks,SeedDiskCentralizer.marking marks⟩ : MarkedGroup) where
  ι := SeedDiskCentralizer.horizontal marks per
  faithful := SeedDiskCentralizer.horizontal_injective marks per
  central := SeedDiskCentralizer.horizontal_commutes marks per
  derived := by
    intro x
    induction x using FreeGroup.induction_on with
    | one => simp
    | of i =>
      rw [SeedDiskCentralizer.horizontal_letter]
      have hz := Subgroup.mem_map_of_mem (Monoid.PushoutI.of (φ := SeedDiskCentralizer.edge marks) i) (zero i)
      rw [map_commutator_eq] at hz
      exact Subgroup.commutator_mono le_top le_top hz
    | inv_of x hx => simpa using hx
    | mul x y hx hy => simpa only [map_mul] using Subgroup.mul_mem _ hx hy


end EmbeddedSurfaces.VerticalSeed
