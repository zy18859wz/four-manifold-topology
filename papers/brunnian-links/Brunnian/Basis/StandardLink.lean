module

public import Brunnian.Basis.Surgery
public import Brunnian.Links.Cores

/-!
# The labelled standard unlink

Choose a basis family in a standard sum and operate on all of it. Move the
resulting caps to the round sphere via the proved recognition calculation,
then read the same diagram backwards. The meridian basis belongs to the
actual compact exterior of the resulting labelled sphere link.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

variable {ι : Type} {H L M R : Region} {u v : ι → V → V} {p f : V → V}

theorem Tubes.post (t : Tubes H M v) (hf : IsDiff f M R) :
    Tubes H R (fun j => f ∘ v j) := by
  refine ⟨fun j => (hf.on_inside 4).toIsEmb.comp (t.emb j),?_⟩
  intro j k hjk
  refine disjoint_left.mpr ?_
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  exact disjoint_left.mp (t.disjoint hjk) ⟨x,hx,rfl⟩
    ⟨y,hy,hf.inj (t.maps k hy) (t.maps j hx) he⟩

theorem Tubes.post_drill (t : Tubes H M v) (hf : IsDiff f M R) :
    IsDiff f (drill H M v) (drill H R (fun j => f ∘ v j)) := by
  apply hf.sdiff
  · exact iUnion_subset fun j => (image_mono inside_subset).trans (t.maps j).image_subset
  · simp only [image_iUnion,image_comp]

theorem CircleSurgery.post (op : CircleSurgery L M u v p) (hf : IsDiff f M R) :
    CircleSurgery L R u (fun j => f ∘ v j) (f ∘ p) :=
  ⟨op.old,op.new.post hf,(op.new.post_drill hf).comp op.outside,
    fun j z hz => congrArg f (op.seamEq j z hz)⟩

/-- Construct the standard system starting from any actual copy of Jₘ. -/
theorem standard_of_j (H : BasisInputs) (P : LinkInputs) (std : HandleFacts)
    (ι : Type) [Finite ι] {Y : Four} (hY : IsJ (Nat.card ι) Y) :
    ∃ D : LinkData ι, Spanned D.L (sphere 4) ∧ D.Y = Y ∧ D.HasBasis := by
  obtain ⟨S⟩ := H.gluing.round
  have hw : WithHandles (Nat.card ι) S.S.pts Y.pts := S.pts.symm ▸ hY.2
  obtain ⟨F⟩ := Basis.construct H.position S.sc hY.1 hw (ι := ι) rfl
  obtain ⟨X,v,p,hop⟩ := H.surgery.construct Y F.tubes
  obtain ⟨he,_⟩ := basis_surgery_all H S.closed S.sc hY.1 hw F.b F.rep hop
  rw [S.pts] at he
  obtain ⟨f,hf⟩ := he.symm
  have op := hop.post hf
  obtain ⟨D,hDY,hDu,hDv,_⟩ := link_of_surgery P hY.1 op
  have hcores : ∃ b : FreeGroup ι ≃* D.Y.π,
      ∀ j, Represents D.Y (D.v j) (b (FreeGroup.of j)) := by
    rw [hDY,hDv]
    exact ⟨F.b,F.rep⟩
  obtain ⟨b,hb⟩ := hcores
  refine ⟨D,?_,hDY,D.hasBasis_of_cores H.surgery std b hb⟩
  unfold LinkData.L
  rw [hDu]
  exact basis_surgery_all_j H hY F.b F.rep op

/-- A standard unlink on any finite label type, with its reverse surgery
and an actual free basis of meridians of the compact exterior. -/
theorem standard_link (H : BasisInputs) (M : MorseInputs) (P : LinkInputs)
    (std : HandleFacts) (ι : Type) [Fintype ι] :
    ∃ D : LinkData ι, Spanned D.L (sphere 4) ∧ IsJ (Fintype.card ι) D.Y ∧ D.HasBasis := by
  obtain ⟨Y,hY⟩ := Morse.exists_j M (Nat.card ι)
  obtain ⟨D,hd,hDY,hb⟩ := standard_of_j H P std ι hY
  exact ⟨D,hd,by rw [hDY,← Nat.card_eq_fintype_card]; exact hY,hb⟩

end Brunnian
