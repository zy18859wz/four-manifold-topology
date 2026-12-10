import EmbeddedSurfaces.Geometry.SeedHalfStrip

/-! An embedded closed strip retracts, after deletion of its central
circle, onto its two exterior banks together with the rest of the space.
Consequently nonseparation of the original circle supplies a path around
the entire open strip. -/
noncomputable section
open Set Function Topology ContinuousMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
attribute [local instance] Classical.propDecidable
namespace EmbeddedSurfaces.Geometry.HalfStrip
open MarkedAnnulusPaths Seed.FirstChords
variable {X : Type} [TopologicalSpace X] [T2Space X]
variable (S : C(Cylinder,X)) (E : IsEmbedding S)
private abbrev C0 := range (S.comp (edgeAt half))
private abbrev Y := ↥(C0 S)ᶜ
private def read (x : Y S) (h : x.val∈range S) := E.toHomeomorph.symm ⟨x.val,h⟩
private theorem read_spec (x : Y S) (h : x.val∈range S) : S (read S E x h)=x.val :=
  congrArg Subtype.val (E.toHomeomorph.apply_symm_apply ⟨x.val,h⟩)
private theorem read_ne (x : Y S) (h : x.val∈range S) : (read S E x h).2≠half := by
  intro he
  have k : ((read S E x h).1,half)=read S E x h := Prod.ext rfl he.symm
  exact x.property ⟨(read S E x h).1,(congrArg S k).trans (read_spec S E x h)⟩
private def retract (x : Y S) : X := if h : x.val∈range S then
    S ((read S E x h).1,if (read S E x h).2≤half then 0 else 1) else x.val
private theorem off (x : Y S) (hx : x.val∉S '' inner) : retract S E x=x.val := by
  classical
  unfold retract
  split_ifs with h t
  · have zero : (read S E x h).2=0 := by
      by_contra ne
      have pos : 0<(read S E x h).2 := lt_of_le_of_ne ((read S E x h).2).property.1 (fun v => ne v.symm)
      exact hx ⟨_,⟨pos,t.trans_lt (by change (1/2:ℝ)<1; norm_num)⟩,read_spec S E x h⟩
    exact (congrArg S (show ((read S E x h).1,0)=read S E x h from Prod.ext rfl zero.symm)).trans (read_spec S E x h)
  · have one : (read S E x h).2=1 := by
      by_contra ne
      have lt : (read S E x h).2<1 := lt_of_le_of_ne ((read S E x h).2).property.2 (fun v => ne v)
      exact hx ⟨_,⟨(show (0:unitInterval)<half by change (0:ℝ)<1/2; norm_num).trans (lt_of_not_ge t),lt⟩,read_spec S E x h⟩
    exact (congrArg S (show ((read S E x h).1,1)=read S E x h from Prod.ext rfl one.symm)).trans (read_spec S E x h)
  · rfl
private def lowerBand := univ (α:=Circle) ×ˢ Icc (0:unitInterval) half
private def upperBand := univ (α:=Circle) ×ˢ Icc half (1:unitInterval)
private theorem contSnap (O : IsOpen (S '' inner)) : Continuous (retract S E) := by
  classical
  let A:= (Subtype.val : Y S→X) ⁻¹' S '' lowerBand
  let B:= (Subtype.val : Y S→X) ⁻¹' S '' upperBand
  let N:= (Subtype.val : Y S→X) ⁻¹' (S '' inner)ᶜ
  have ac : IsClosed A := (((isCompact_univ.prod isCompact_Icc).image S.continuous).isClosed).preimage continuous_subtype_val
  have bc : IsClosed B := (((isCompact_univ.prod isCompact_Icc).image S.continuous).isClosed).preimage continuous_subtype_val
  have nc : IsClosed N := O.isClosed_compl.preimage continuous_subtype_val
  have cover : A∪B∪N=univ := by
    apply eq_univ_iff_forall.mpr; intro x
    by_cases h : x.val ∈S '' inner
    · obtain ⟨q,_,eqn⟩:=h
      rcases le_total q.2 half with kt|tk
      · exact Or.inl (Or.inl ⟨q,⟨mem_univ _,q.2.property.1,kt⟩,eqn⟩)
      · exact Or.inl (Or.inr ⟨q,⟨mem_univ _,tk,q.2.property.2⟩,eqn⟩)
    · exact Or.inr h
  have cap {P : Set (Y S)} (t : unitInterval) (within : ∀ p∈P,p.val∈range S)
      (which : ∀ p (hp : p∈P), (if (read S E p (within p hp)).2≤half then (0:unitInterval) else 1)=t) :
      ContinuousOn (retract S E) P := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let points : C(P,range S) := ⟨fun p => ⟨p.val.val,within p.val p.property⟩,(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    have c : Continuous (fun p : P => S ((E.toHomeomorph.symm (points p)).1,t)) :=
      S.continuous.comp ((continuous_fst.comp (E.toHomeomorph.symm.continuous.comp points.continuous)).prodMk continuous_const)
    apply c.congr; intro p
    change _=retract S E p.val
    rw [retract,dif_pos (within p.val p.property),which p.val p.property]; rfl
  have a : ContinuousOn (retract S E) A := by
    apply cap (P:=A) 0 (fun _ ⟨q,_,e⟩ => ⟨q,e⟩)
    rintro p ⟨q,hq,e⟩
    have k : read S E p ⟨q,e⟩=q := E.injective ((read_spec S E p _).trans e.symm)
    rw [k,if_pos hq.2.2]
  have b : ContinuousOn (retract S E) B := by
    apply cap (P:=B) 1 (fun _ ⟨q,_,e⟩ => ⟨q,e⟩)
    rintro p ⟨q,hq,e⟩
    have k : read S E p ⟨q,e⟩=q := E.injective ((read_spec S E p _).trans e.symm)
    have ne : q.2≠half := k ▸ read_ne S E p _
    rw [k,if_neg (lt_of_le_of_ne hq.2.1 ne.symm).not_ge]
  have n : ContinuousOn (retract S E) N := continuous_subtype_val.continuousOn.congr (fun p hp => off S E p hp)
  exact continuousOn_univ.mp (cover ▸ (a.union_of_isClosed b ac bc).union_of_isClosed n (ac.union bc) nc)

include E in
theorem outside_of_connected (O : IsOpen (S '' inner)) (nonsep : IsPathConnected (C0 S)ᶜ) :
    JoinedIn (S '' inner)ᶜ (S upper) (S lower) := by
  classical
  have ends (z : Circle) (t : unitInterval) (ht : t=0 ∨ t=1) : S (z,t) ∉ S '' inner := by
    rintro ⟨y,⟨a,b⟩,e⟩
    have k:=congrArg (fun p : Cylinder => p.2) (E.injective e)
    rcases ht with rfl|rfl
    · exact a.ne' k
    · exact b.ne k
  have sub : C0 S⊆ S '' inner := by
    rintro _ ⟨z,rfl⟩
    exact ⟨(z,half),⟨show (0:ℝ)<1/2 by norm_num,show (1/2:ℝ)<1 by norm_num⟩,rfl⟩
  let u : Y S := ⟨S upper,fun h => ends 1 1 (Or.inr rfl) (sub h)⟩
  let l : Y S := ⟨S lower,fun h => ends 1 0 (Or.inl rfl) (sub h)⟩
  obtain ⟨p⟩:=(nonsep.joinedIn _ u.property _ l.property).joined_subtype
  have avoids (x : Y S) : retract S E x ∉ S '' inner := by
    unfold retract
    split_ifs with h t
    · exact ends _ _ (Or.inl rfl)
    · exact ends _ _ (Or.inr rfl)
    · exact fun ⟨q,_,e⟩ => h ⟨q,e⟩
  let way:=p.map (contSnap S E O)
  exact ⟨way.cast (off S E u (ends _ _ (Or.inr rfl))).symm (off S E l (ends _ _ (Or.inl rfl))).symm,fun t => avoids (p t)⟩
end EmbeddedSurfaces.Geometry.HalfStrip
#print axioms EmbeddedSurfaces.Geometry.HalfStrip.outside_of_connected
