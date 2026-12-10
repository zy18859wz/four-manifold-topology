import DiskUnmarkedAbsence

/-! A centerless subgroup of a realizing centralizer embeds in its knot quotient. -/
noncomputable section
namespace EmbeddedSurfaces.DiskForeignSubgroup
open Function MarkedRecognition RecognizedTower Amalgam Alexander DiskUnmarkedAbsence
universe u
variable {G K : Type u} [Group G] [Group K] {F : MarkedGroup.{u}}

theorem embeds {μ : G} {C : Subgroup G} {u : C} (r : Realizes μ F.mark.meridian C u)
    (i : K →* G) (hi : Injective i) (within : i.range ≤ C) (hz : Subgroup.center K=⊥) :
    ∃ f : K →* F.carrier, Injective f := by
  let j := i.codRestrict C (fun k => within ⟨k,rfl⟩)
  have hj : Injective j := fun _ _ he => hi (congrArg Subtype.val he)
  obtain ⟨e,_⟩ := r.quotientMark
  refine ⟨e.toMonoidHom.comp ((QuotientGroup.mk' (Subgroup.center C)).comp j),e.injective.comp ?_⟩
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro k hk
  change QuotientGroup.mk (j k) = (1 : C ⧸ Subgroup.center C) at hk
  have hc := (QuotientGroup.eq_one_iff (j k)).mp hk
  rw [←hz,Subgroup.mem_center_iff]
  intro t
  apply hj
  simpa only [map_mul] using Subgroup.mem_center_iff.mp hc (j t)

private theorem right_excluded {μ : G} {C : Subgroup G} {u : C} (hr : Realizes μ F.mark.meridian C u)
    (j : K × RimSurgery.Cyclic →* G) (hj : Injective j) (within : C ≤ j.range)
    (cent : ∀ w : K, w≠1 → ∀ x y : K, Commute x w → Commute y w → Commute x y)
    (hz : Subgroup.center K=⊥) (sep : ¬∃ f : K →* F.carrier, Injective f) : False := by
  obtain ⟨w,_,_,cw⟩ := hr.centralizer
  have hw : w ∈ C := cw ▸ Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl w)
  obtain ⟨⟨z,t⟩,zw⟩ := within hw
  by_cases h : z=1
  · subst z
    apply sep (embeds hr (j.comp (MonoidHom.inl K _)) (hj.comp (fun _ _ e => congrArg Prod.fst e)) _ hz)
    rintro _ ⟨k,rfl⟩
    rw [cw,Subgroup.mem_centralizer_singleton_iff,←zw]
    exact ((Prod.commute_iff.mpr ⟨Commute.one_right k,Commute.one_left t⟩).map j)
  · obtain ⟨a,b,no⟩ := hr.nonabelian
    obtain ⟨v,hv⟩ := within a.property
    obtain ⟨l,hl⟩ := within b.property
    have comm {b : C} {x : K×RimSurgery.Cyclic} (he : j x=b.val) : Commute x.1 z := by
      have mem : b.val ∈ Subgroup.centralizer {w} := (show b.val ∈ C from b.property) |> fun hb => cw ▸ hb
      have hc := Subgroup.mem_centralizer_singleton_iff.mp mem
      rw [←zw,←he] at hc
      exact (Prod.commute_iff.mp ((commute_map_iff hj).mp hc)).1
    apply no
    apply (commute_map_iff C.subtype_injective).mp
    change Commute a.val b.val
    rw [←hv,←hl]
    exact (Prod.commute_iff.mpr ⟨cent z h _ _ (comm hv) (comm hl),Commute.all _ _⟩).map j

variable (l : RimSurgery.Cyclic × RimSurgery.Cyclic →* G) (b : Marking K)
local notation "n" => RimSurgery.knotEdge b.meridian
local notation "Linc" => left l n
local notation "Rinc" => right l n
local notation "W" => GroupPushout l n

theorem rim (hl : Injective l) (χ : W →* RimSurgery.Cyclic) (rightχ : ∀ v, χ (Rinc v)=b.character v.1)
    (nonmeta : ∃ s t : commutator F.carrier, ¬Commute s t) (old : All G F)
    (cent : ∀ w : K, w≠1 → ∀ x y : K, Commute x w → Commute y w → Commute x y)
    (hz : Subgroup.center K=⊥) (sep : ¬∃ f : K →* F.carrier, Injective f) : All W F := by
  let hn := (Rim.proj_split b).injective
  have hj : Injective Rinc := by
    apply Monoid.PushoutI.of_injective (i := true)
    intro k
    cases k <;> assumption
  let T := Segment.tree l n hl hn
  let E := ((Linc).comp l).range
  have ab : ∀ x∈E, ∀ y∈E, Commute x y := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact (Commute.all x y).map _
  intro μ C u hr
  obtain ⟨x,hx,hne,hc⟩ := hr.centralizer
  have ell : T.IsElliptic x := by
    by_contra hh
    obtain ⟨s,t,no⟩ := hr.nonmetabelian nonmeta
    apply no
    have met := TreeClassification.hyperbolic_metabelian T (show T.IsHyperbolic x from hh) (fun e => by
      obtain ⟨q,eqn⟩ := Segment.dart_stabilizer l n hl hn e
      rw [eqn]
      rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      exact (ab a ha b hb).map _)
    rw [←hc] at met
    exact met _ _
  obtain ⟨e,he⟩ | ⟨v,hv⟩ := TreeClassification.elliptic_alternatives T ell
  · obtain ⟨q,heq⟩ := Segment.dart_stabilizer l n hl hn e
    rw [heq] at he
    obtain ⟨_,⟨⟨s,t⟩,rfl⟩,he⟩ := he
    let f := MulAut.conj q
    have fX : f (Rinc (n (s,t)))=x := by
      rw [←edge_identification]; exact he
    have der : χ x=1 := Group.Abelianization.commutator_le_ker χ hx
    rw [←fX] at der
    change χ (q * Rinc (n (s,t)) * q⁻¹)=1 at der
    rw [map_mul,map_mul,map_inv,mul_inv_cancel_comm,rightχ] at der
    change b.character (b.meridian ^ s.toAdd)=1 at der
    have hs : s=1 := ((character_powers b s).symm.trans der)
    subst s
    have pure : f (Rinc (1,t))=x := by simpa [RimSurgery.knotEdge] using fX
    let emb := f.toMonoidHom.comp ((Rinc).comp (MonoidHom.inl K _))
    apply sep (embeds hr emb (f.injective.comp (hj.comp (fun _ _ e => congrArg Prod.fst e))) _ hz)
    rintro _ ⟨k,rfl⟩
    rw [hc,Subgroup.mem_centralizer_singleton_iff,←pure]
    exact (((Prod.commute_iff.mpr ⟨Commute.one_right k,Commute.one_left t⟩).map Rinc).map f)
  · obtain ⟨q,h|h⟩ := Segment.vertex_stabilizer l n hl hn v
    · have inc := unconjugate_le ((hc ▸ hv).trans h.le)
      exact DiskUnmarkedAbsence.retract Linc _ (retract_left l n _ (Rim.proj_split b)) (hr.conjugate q⁻¹) inc old
    · have inc := unconjugate_le ((hc ▸ hv).trans h.le)
      exact right_excluded (hr.conjugate q⁻¹) Rinc hj inc cent hz sep

end EmbeddedSurfaces.DiskForeignSubgroup
#print axioms EmbeddedSurfaces.DiskForeignSubgroup.embeds
#print axioms EmbeddedSurfaces.DiskForeignSubgroup.rim
