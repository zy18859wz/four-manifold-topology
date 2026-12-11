import SurfaceConcordance.GluePatch

/-! Closed pieces and their common seams. The gluing data record the embeddings of
the exteriors and the identified points. The topological comparison is a theorem. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

variable {ι A S X : Type*} {B : ι → Type*} [TopologicalSpace A]
    [∀ i, TopologicalSpace (B i)] [TopologicalSpace X]
    {a : ι → S → A} {b : ∀ i, S → B i}
    {T : Type*} [TopologicalSpace T] {d : S → T}
namespace Patch.Halves
variable (C : Patch.Halves (B:=fun _ => A) a d)

def apart : Prop := ∀ i j, i ≠ j → ∀ x y, C.c i x ≠ C.c j y

def single (i : ι) : Patch.Halves (B:=fun _ : Unit => A) (fun _ => a i) d :=
  ⟨fun _ => C.c i,fun _ => C.emb i,fun _ => C.lip i⟩

end Patch.Halves
namespace Joined
variable (F : Joined a b X) (L : Patch.Halves (B:=fun _ => A) a d)
    (R : Patch.Halves b d)
def outer (i : ι) := (F.turn i).region (L.single i)
theorem base_outer (i x) : F.base x ∈ F.outer L i ↔ x ∈ range (L.c i) :=
  (F.turn i).limb_mem (L.single i) () x
theorem in_outer (i y) : F.limb i y ∈ F.outer L i :=
  (F.turn i).mem (L.single i) y

theorem pre_outer {i j : ι} (h : L.apart) (ne : j ≠ i) (y) :
    F.limb j y ∉ F.outer L i := by
  rintro (⟨x,e⟩|h')
  · exact F.disj _ _ ne _ _ e.symm
  obtain ⟨_,v,e⟩ := mem_iUnion.mp h'
  obtain ⟨u,hu,-⟩ := (F.seam j (L.c i v) y).mp e
  exact h j i ne _ _ ((L.lip _ _).trans hu)

theorem open_outer [Finite ι] (h : L.apart) (i) : IsOpen (F.outer L i) := by
  apply isClosed_compl_iff.mp
  apply F.closed
  · rw [preimage_compl,show F.base ⁻¹' F.outer L i = range (L.c i) from Set.ext (F.base_outer L i)]
    exact (L.emb i).isOpen_range.isClosed_compl
  intro j
  by_cases e : j = i
  · subst j
    rw [preimage_compl,show F.limb i ⁻¹' F.outer L i = univ from
        eq_univ_iff_forall.mpr (F.in_outer L i),compl_univ]
    exact isClosed_empty
  rw [show F.limb j ⁻¹' (F.outer L i)ᶜ = univ from eq_univ_iff_forall.mpr (F.pre_outer L h e)]
  exact isClosed_univ

theorem apart_outer (h : L.apart) : Pairwise fun i j => Disjoint (F.outer L i) (F.outer L j) := by
  intro i j e
  rw [disjoint_left]
  intro p hp hq
  rcases F.covers p with ⟨x,rfl⟩|⟨u,y,rfl⟩
  · obtain ⟨v,rfl⟩ := (F.base_outer L _ _).mp hp
    obtain ⟨w,hw⟩ := (F.base_outer L _ _).mp hq
    exact h i j e _ _ hw.symm
  by_cases r : u = i
  · subst u
    exact F.pre_outer L h e _ hq
  exact F.pre_outer L h r _ hp

theorem entire : F.patch.region R ∪ (⋃ i, F.outer L i) = univ := by
  apply eq_univ_iff_forall.mpr
  intro p
  rcases F.covers p with ⟨x,rfl⟩|⟨i,y,rfl⟩
  · exact .inl (F.patch.mem _ x)
  exact .inr (mem_iUnion.mpr ⟨i,F.in_outer _ i y⟩)

def overlap (i) := F.patch.region R ∩ F.outer L i

theorem overlap_base (i x) : F.base x ∈ F.overlap L R i ↔ x ∈ range (L.c i) :=
  ⟨fun h => (F.base_outer L i x).mp h.2,fun h => ⟨F.patch.mem _ x,(F.base_outer L i x).mpr h⟩⟩

theorem overlap_limb (i y) : F.limb i y ∈ F.overlap L R i ↔ y ∈ range (R.c i) :=
  ⟨fun h => (F.patch.limb_mem R i y).mp h.1,fun h => ⟨(F.patch.limb_mem R i y).mpr h,F.in_outer _ i y⟩⟩

def halves (i : ι) : Joined (fun _ : Unit => d) (B:=fun _ => T)
    (fun _ => d) (F.overlap L R i) where
  base := Set.codRestrict (F.base ∘ L.c i) _ (fun y => (F.overlap_base L R i _).mpr ⟨y,rfl⟩)
  limb := fun _ => Set.codRestrict (F.limb i ∘ R.c i) _ (fun y => (F.overlap_limb L R i _).mpr ⟨y,rfl⟩)
  left := by
    apply restrictClosed (F.left.isEmbedding.comp (L.emb i).isEmbedding) _ F.left.isClosed_range
    intro p hp
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := (F.overlap_base L R i x).mp hp
      exact ⟨y,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨_,rfl⟩
  right := by
    intro j
    apply restrictClosed ((F.right i).isEmbedding.comp (R.emb i).isEmbedding) _
      (F.right i).isClosed_range
    intro p hp
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := (F.overlap_limb L R i x).mp hp
      exact ⟨y,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨_,rfl⟩
  disj := by intros j k e; exact (e (Subsingleton.elim _ _)).elim
  seam := by
    intro j x y
    rw [Subtype.ext_iff]
    change F.base (L.c i x) = F.limb i (R.c i y) ↔ _
    rw [F.seam]
    simp only [← L.lip,← R.lip,(L.emb i).isEmbedding.injective.eq_iff,
      (R.emb i).isEmbedding.injective.eq_iff]
  covers := by
    intro p
    have hp := p.property
    rcases hp.2 with ⟨y,hy⟩|h
    · change F.limb i y = p.val at hy
      rw [← hy] at hp
      obtain ⟨v,rfl⟩ := (F.overlap_limb L R i y).mp hp
      exact .inr ⟨(),v,Subtype.ext hy⟩
    obtain ⟨_,v,hv⟩ := mem_iUnion.mp h
    exact .inl ⟨v,Subtype.ext hv⟩

end Joined
end SurfaceConcordance.Sum.Glue
