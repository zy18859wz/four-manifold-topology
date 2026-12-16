module

public import Brunnian.Finite.Proper
public import Brunnian.Finite.Embed
public import Brunnian.Essential.Main

/-!
# Lifting the boundary of a finite cover

For a prescribed connected cover of a submanifold, the subgroup pullback
criterion characterizes extensions to a commutative square of embeddings.
We use it with the standard power cover and prove that its image exhausts
the boundary by counting the fibers of the two maps.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set

theorem SmoothCoverOn.identity (X : Region) : SmoothCoverOn 1 id X X := by
  refine ⟨(IsDiff.id X).maps,(IsDiff.id X).onto,?_,.of_diff (.id X),?_⟩
  · change IsCoveringMap (@id X)
    apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
    exact (Homeomorph.refl X).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
      (fun x _ => Set.finite_singleton x) (fun _ _ => ⟨(Homeomorph.refl X).toOpenPartialHomeomorph,
        mem_univ _,rfl⟩)
  · intro y hy
    let : Unique (FiberOn id X y) :=
      { default := ⟨⟨y,hy⟩,rfl⟩
        uniq := fun a => Subtype.ext (Subtype.ext a.property) }
    exact ⟨inferInstanceAs (Finite (FiberOn id X y)),Nat.card_unique (α := FiberOn id X y)⟩

theorem seam_self_cover (C : Branched.ComplexSheets) {A : Region} (h : Diffeomorphic A seam)
    {d : ℕ} (hd : 0 < d) : ∃ f, SmoothCoverOn d f A A := by
  by_cases hd' : d = 1
  · exact hd'.symm ▸ ⟨id,.identity A⟩
  obtain ⟨g,hg⟩ := h
  obtain ⟨k,hk,_⟩ := hg.inverse_exists
  exact ⟨_,((Branched.seam_cover C (d := d) (by omega)).pre hg).post hk⟩

namespace Cover
variable {M T : Four} {d n : ℕ} {A B : Body n} {f : V → V}

/-- The full inverse image is exhausted once the sheet counts agree. -/
theorem image_lift (p : Cover T M) (hp : p.Degree d)
    (a : Emb A M) (b : Emb B T) (hf : SmoothCoverOn d f B.pts A.pts)
    (eq : EqOn (p.f ∘ b.f) (a.f ∘ f) B.pts) :
    b.f '' B.pts = T.pts ∩ p.f ⁻¹' (a.f '' A.pts) := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨b.emb.maps hx,_,hf.maps hx,(eq hx).symm⟩
  · rintro x ⟨hx,y,hy,e⟩
    let z : M.pts := ⟨a.f y,a.emb.maps hy⟩
    let F : FiberOn f B.pts y → p.Fiber z := fun t =>
      ⟨⟨b.f t.val.val,b.emb.maps t.val.property⟩,
        (eq t.val.property).trans (congrArg a.f t.property)⟩
    have hi : Injective F := fun t w h =>
      Subtype.ext (Subtype.ext (b.emb.inj t.val.property w.val.property
        (congrArg (fun u : p.Fiber z => u.val.val) h)))
    let := (hp z).1
    let : Finite (FiberOn f B.pts y) := (hf.degree _ hy).1
    have hs := ((Nat.bijective_iff_injective_and_card F).mpr
      ⟨hi,(hf.degree _ hy).2.trans (hp z).2.symm⟩).2
    obtain ⟨t,ht⟩ := hs ⟨⟨x,hx⟩,e.symm⟩
    exact ⟨t.val.val,t.val.property,congrArg (fun u : p.Fiber z => u.val.val) ht⟩

theorem iso_of_square (p : Cover T M) (hp : Injective p.π) (a : Emb A M)
    (ha : Bijective a.π) (b : Emb B T) (φ : B.π →* A.π) (hi : Injective φ)
    (e : p.π.comp b.π = a.π.comp φ) (r : φ.range = p.π.range.comap a.π) :
    Bijective b.π := by
  constructor
  · intro x y he
    apply hi
    apply ha.1
    change a.π.comp φ x = a.π.comp φ y
    rw [← e,MonoidHom.comp_apply,MonoidHom.comp_apply,he]
  · intro y
    obtain ⟨x,hx⟩ := ha.2 (p.π y)
    have h : x ∈ φ.range := by
      rw [r,Subgroup.mem_comap,hx]
      exact ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := h
    exact ⟨z,hp ((DFunLike.congr_fun e z).trans hx)⟩

theorem boundary (p : Cover T M) (hp : p.Degree d) (C : Branched.ComplexSheets)
    (I : Branched.IndexTheorem) (L : EmbedPullback) (P : ProductInputs)
    (h : BoundaryIso M) : BoundaryIso T := by
  obtain ⟨A,a,hA,hD,ha,ba⟩ := h
  obtain ⟨z⟩ := P.seamGroup A hD
  have hd := p.degree_pos hp
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨f,hf⟩ := seam_self_cover C hD hd
  obtain ⟨φ,hφ⟩ := Induces.exists_of_continuous A A hf.localDiff.smooth.continuousOn hf.maps
  obtain ⟨hi,hj⟩ := I hf hφ
  obtain ⟨ip,jp⟩ := I (SmoothCoverOn.of_cover p hp) p.induced
  have hidx : (p.π.range.comap a.π).index = d :=
    (Subgroup.index_comap_of_surjective _ ba.2).trans jp
  have hr := (Branched.index_subgroup z hj).trans (Branched.index_subgroup z hidx).symm
  obtain ⟨b,heq,e⟩ := L a p hf hφ hr
  have hb := p.iso_of_square ip a ba b φ hi e hr
  have hi' := p.image_lift hp a b hf heq
  rw [ha,image_id,hA] at hi'
  have im : b.f '' A.pts = bd4 T.pts := by
    rw [hA,hi']
    exact Set.ext fun x => ⟨fun hx =>
      ⟨hx.1,(p.localDiff.inside_iff hx.1).not.mp hx.2.2⟩,fun hx =>
      ⟨hx.1,p.maps hx.1,(p.localDiff.inside_iff hx.1).not.mpr hx.2⟩⟩
  have bf : IsDiff b.f A.pts (bd4 T.pts) := b.emb.on_image Subset.rfl im
  obtain ⟨B,hB⟩ := Partner.model_image bf
  have bf' : IsDiff b.f A.pts B.pts := hB.symm ▸ bf
  let k := Emb.ofMap A B bf'.toIsEmb
  let j := Emb.incl B T (hB.symm ▸ edge_subset)
  exact ⟨B,j,hB,(show Diffeomorphic A.pts B.pts from ⟨_,bf'⟩).symm.trans hD,rfl,
    Partner.iso_after j k (k.bijective bf') (Partner.same_iso b _ (fun _ _ => rfl) hb)⟩

end Cover
end Brunnian
