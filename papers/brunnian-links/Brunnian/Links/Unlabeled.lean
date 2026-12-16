module

public import Brunnian.CoveringLink.Unknot
public import Brunnian.Partner.SphereBodies

/-!
# A spanning condition on the underlying subset

For a finite disjoint union of smooth spheres the components are intrinsic.
Consequently a description by arbitrary disjoint spanning disks of that
subset can be indexed by the original label set, without any choice of
orientation, parametrization or meridian system.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

variable {ι κ : Type} {X Y A B : Region} {L : ι → Region} {K : κ → Region}

theorem Pieces.contained [Finite ι] (h : Pieces L) (hA : IsPreconnected A)
    (s : A ⊆ ⋃ i, L i) {i : ι} (ne : (A ∩ L i).Nonempty) : A ⊆ L i := by
  obtain ⟨O,ho,so,eq⟩ := h.isolate i
  intro x hx
  by_contra hn
  obtain ⟨z,hz,a,b⟩ := hA O (L i)ᶜ ho (h.compact i).isClosed.isOpen_compl
    (fun y _ => (em (y ∈ L i)).imp (fun b => so b) (fun b => b)) (ne.mono (inter_subset_inter_right _ so))
    ⟨x,hx,hn⟩
  exact b (eq.le ⟨s hz,a⟩).1

theorem SphereSystem.pieces (h : SphereSystem L X) : Pieces L := by
  refine ⟨fun i => ?_,h.disjoint⟩
  obtain ⟨f,hf⟩ := h.spheres i
  rw [← hf.image]
  exact (Relative.compact_sphere _).image_of_continuousOn hf.smooth.continuousOn

theorem SphereSystem.connected (h : SphereSystem L X) (i : ι) : IsConnected (L i) := by
  obtain ⟨f,hf⟩ := h.spheres i
  rw [← hf.image]
  exact (SphericalCharts.path_sphere (n := 2) (by decide) (by decide)).isConnected.image
    _ hf.smooth.continuousOn

theorem SphereSystem.labels [Finite ι] [Finite κ] (h : SphereSystem L X)
    (k : SphereSystem K Y) (e : (⋃ i, L i) = ⋃ j, K j) :
    ∃ σ : ι ≃ κ, ∀ i, L i = K (σ i) := by
  have both (i : ι) (j : κ) (a : (L i ∩ K j).Nonempty) : L i = K j := by
    refine Subset.antisymm (k.pieces.contained (h.connected i).2
      ((subset_iUnion L i).trans e.le) a) ?_
    exact h.pieces.contained (k.connected j).2 ((subset_iUnion K j).trans e.ge)
      (inter_comm _ _ ▸ a)
  have ex (i : ι) : ∃ j, L i = K j := by
    obtain ⟨x,hx⟩ := (h.connected i).1
    obtain ⟨j,hj⟩ := mem_iUnion.mp (e.le (mem_iUnion.mpr ⟨i,hx⟩))
    exact ⟨j,both i j ⟨x,hx,hj⟩⟩
  choose σ he using ex
  have bi : Bijective σ := by
    constructor
    · intro i j eq
      obtain ⟨x,hx⟩ := (h.connected i).1
      have a : L i = L j := by rw [he i,he j,eq]
      exact h.pieces.index hx (a.le hx)
    · intro j
      obtain ⟨x,hx⟩ := (k.connected j).1
      obtain ⟨i,hi⟩ := mem_iUnion.mp (e.ge (mem_iUnion.mpr ⟨j,hx⟩))
      exact ⟨i,k.pieces.index ((he i).le hi) hx⟩
  exact ⟨Equiv.ofBijective σ bi,he⟩

/-- A subset formed by the boundaries of a finite disjoint collection
of smoothly embedded three-balls. -/
def SpannedSet (X A : Region) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (K : κ → Region), Spanned K X ∧ (⋃ j, K j) = A

theorem SphereSystem.spannedSet [Finite ι] (h : SphereSystem L X) :
    SpannedSet X (⋃ i, L i) ↔ Spanned L X := by
  refine ⟨?_,fun a => ⟨ι,inferInstance,L,a,rfl⟩⟩
  rintro ⟨κ,hκ,K,a,e⟩
  obtain ⟨σ,hs⟩ := h.labels a.system e.symm
  have he : L = K ∘ σ := funext hs
  rw [he]
  exact a.reindex σ.injective

theorem SpannedSet.map (h : SpannedSet X A) {f : V → V} (e : IsEmb f X Y)
    (he : f '' A = B) : SpannedSet Y B := by
  obtain ⟨κ,hκ,K,a,rfl⟩ := h
  refine ⟨κ,hκ,fun j => f '' K j,a.map e (fun _ => rfl),?_⟩
  rwa [image_iUnion] at he

theorem IsDiff.spannedSet_iff {f : V → V} (e : IsDiff f X Y) (s : A ⊆ X)
    (he : f '' A = B) : SpannedSet X A ↔ SpannedSet Y B := by
  obtain ⟨g,hg,hl,_⟩ := e.inverse_exists
  exact ⟨fun a => a.map e.toIsEmb he,
    fun b => b.map hg.toIsEmb (LeftInvOn.undo_image hl s he)⟩

end Brunnian
